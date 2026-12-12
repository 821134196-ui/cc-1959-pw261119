import Lake
open Lake DSL

package recon where
  version := v!"0.1.0"

lean_lib Recon

extern_lib reconsha (pkg : NPackage __name__) := do
  let buildDir := pkg.buildDir / "c"
  let lib := buildDir / "libreconsha.a"
  buildFileAfterDep lib (← inputDir (pkg.dir / "C") false (fun p => p.extension == some "c"))
    (fun srcs => do
      IO.FS.createDirAll buildDir
      let li ← getLeanInstall
      let objs ← srcs.mapM fun src => do
        let obj := buildDir / (src.fileName.getD "x" ++ ".o")
        proc { cmd := li.leanc.toString,
               args := #["-O3", "-fno-builtin", "-fno-stack-protector",
                         "-c", src.toString, "-o", obj.toString,
                         "-I", li.includeDir.toString] }
        return obj
      proc { cmd := (li.sysroot / "bin" / "llvm-ar").toString,
             args := #["rcs", lib.toString] ++ objs.map (·.toString) })

@[default_target] lean_exe recon where
  root := `Recon.Main
  extraDepTargets := #[`reconsha]
  supportInterpreter := true
