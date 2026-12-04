module

public import ChemProofs.CPEOcticCoverAssembly
public import ChemProofs.CPEOcticCoverData

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checkedTile3 : Covered affineOuterLeaf ⟨⟨2583333333333332,3499999999999999⟩,⟨2499999999999999,3333333333333333⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 3) (by decide +kernel)

theorem checkedTile11 : Covered affineOuterLeaf ⟨⟨4416666666666666,4874999999999999⟩,⟨2499999999999999,3333333333333333⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 11) (by decide +kernel)

theorem checkedTile19 : Covered affineOuterLeaf ⟨⟨3958333333333332,4416666666666666⟩,⟨4583333333333333,5000000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 19) (by decide +kernel)

theorem checkedTile21 : Covered affineOuterLeaf ⟨⟨4416666666666666,4531249999999999⟩,⟨3749999999999999,3958333333333332⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 21) (by decide +kernel)

theorem checkedTile22 : Covered affineOuterLeaf ⟨⟨4531249999999999,4645833333333332⟩,⟨3749999999999999,3958333333333332⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 22) (by decide +kernel)

theorem checkedTile32 : Covered affineOuterLeaf ⟨⟨5104166666666666,5218749999999999⟩,⟨3333333333333333,3541666666666666⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 32) (by decide +kernel)

theorem checkedTile46 : Covered affineOuterLeaf ⟨⟨4760416666666665,4789062499999998⟩,⟨4739583333333332,4791666666666666⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 46) (by decide +kernel)

theorem checkedTile52 : Covered affineOuterLeaf ⟨⟨4645833333333332,4760416666666665⟩,⟨4791666666666666,5000000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 52) (by decide +kernel)

theorem checkedTile53 : Covered affineOuterLeaf ⟨⟨4760416666666665,4817708333333332⟩,⟨4791666666666666,4895833333333333⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 53) (by decide +kernel)

theorem checkedTile62 : Covered affineOuterLeaf ⟨⟨5018229166666665,5046874999999999⟩,⟨4531249999999999,4583333333333333⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 62) (by decide +kernel)

theorem checkedTile73 : Covered affineOuterLeaf ⟨⟨5247395833333332,5276041666666666⟩,⟨4322916666666665,4348958333333332⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 73) (by decide +kernel)

theorem checkedTile78 : Covered affineOuterLeaf ⟨⟨5276041666666666,5304687499999999⟩,⟨4322916666666665,4374999999999999⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 78) (by decide +kernel)

theorem checkedTile91 : Covered affineOuterLeaf ⟨⟨5104166666666666,5161458333333332⟩,⟨4531249999999999,4583333333333333⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 91) (by decide +kernel)

theorem checkedTile97 : Covered affineOuterLeaf ⟨⟨5218749999999999,5333333333333333⟩,⟨4479166666666666,4583333333333333⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 97) (by decide +kernel)

theorem checkedTile101 : Covered affineOuterLeaf ⟨⟨4932291666666665,4960937499999998⟩,⟨4583333333333333,4635416666666666⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 101) (by decide +kernel)

theorem checkedTile108 : Covered affineOuterLeaf ⟨⟨4932291666666665,4989583333333332⟩,⟨4687499999999999,4791666666666666⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 108) (by decide +kernel)

theorem checkedTile116 : Covered affineOuterLeaf ⟨⟨5333333333333333,6249999999999999⟩,⟨1666666666666666,2499999999999999⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 116) (by decide +kernel)

theorem checkedTile127 : Covered affineOuterLeaf ⟨⟨5906249999999999,6020833333333332⟩,⟨2708333333333332,2916666666666666⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 127) (by decide +kernel)

theorem checkedTile133 : Covered affineOuterLeaf ⟨⟨6249999999999999,6708333333333332⟩,⟨1666666666666666,2083333333333332⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 133) (by decide +kernel)

theorem checkedTile135 : Covered affineOuterLeaf ⟨⟨6249999999999999,6364583333333332⟩,⟨2291666666666665,2499999999999999⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 135) (by decide +kernel)

theorem checkedTile149 : Covered affineOuterLeaf ⟨⟨6708333333333332,6937499999999999⟩,⟨2291666666666665,2499999999999999⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 149) (by decide +kernel)

theorem checkedTile153 : Covered affineOuterLeaf ⟨⟨6479166666666665,6708333333333332⟩,⟨2499999999999999,2916666666666666⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 153) (by decide +kernel)

theorem checkedTile165 : Covered affineOuterLeaf ⟨⟨5333333333333333,5447916666666666⟩,⟨3958333333333332,4062499999999999⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 165) (by decide +kernel)

theorem checkedTile171 : Covered affineOuterLeaf ⟨⟨5476562499999999,5505208333333332⟩,⟨4140624999999999,4166666666666666⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 171) (by decide +kernel)

theorem checkedTile177 : Covered affineOuterLeaf ⟨⟨5562499999999999,5677083333333332⟩,⟨3749999999999999,3854166666666665⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 177) (by decide +kernel)

theorem checkedTile184 : Covered affineOuterLeaf ⟨⟨5763020833333332,5791666666666666⟩,⟨3854166666666665,3880208333333331⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 184) (by decide +kernel)

theorem checkedTile189 : Covered affineOuterLeaf ⟨⟨5562499999999999,5591145833333332⟩,⟨4010416666666665,4062499999999999⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 189) (by decide +kernel)

theorem checkedTile197 : Covered affineOuterLeaf ⟨⟨5591145833333332,5619791666666665⟩,⟨4062499999999999,4114583333333332⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 197) (by decide +kernel)

theorem checkedTile209 : Covered affineOuterLeaf ⟨⟨5791666666666666,5848958333333332⟩,⟨3749999999999999,3802083333333332⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 209) (by decide +kernel)

theorem checkedTile213 : Covered affineOuterLeaf ⟨⟨5848958333333332,5906249999999999⟩,⟨3749999999999999,3802083333333332⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 213) (by decide +kernel)

theorem checkedTile229 : Covered affineOuterLeaf ⟨⟨5419270833333332,5447916666666666⟩,⟨4192708333333332,4218749999999999⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 229) (by decide +kernel)

theorem checkedTile235 : Covered affineOuterLeaf ⟨⟨5390624999999999,5447916666666666⟩,⟨4270833333333332,4374999999999999⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 235) (by decide +kernel)

theorem checkedTile241 : Covered affineOuterLeaf ⟨⟨5333333333333333,5562499999999999⟩,⟨4374999999999999,4583333333333333⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 241) (by decide +kernel)

theorem checkedTile243 : Covered affineOuterLeaf ⟨⟨5333333333333333,5791666666666666⟩,⟨4583333333333333,5000000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 243) (by decide +kernel)

theorem checkedTile246 : Covered affineOuterLeaf ⟨⟨6249999999999999,7166666666666666⟩,⟨4166666666666666,5000000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 246) (by decide +kernel)

theorem checkedTile249 : Covered affineOuterLeaf ⟨⟨7281249999999999,7395833333333332⟩,⟨1666666666666666,1874999999999999⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 249) (by decide +kernel)

theorem checkedTile256 : Covered affineOuterLeaf ⟨⟨7624999999999999,7854166666666666⟩,⟨1874999999999999,2083333333333332⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 256) (by decide +kernel)

theorem checkedTile269 : Covered stripLeaf ⟨⟨4760937500000000,4781250000000000⟩,⟨-20000000000000,20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 269) (by decide +kernel)

theorem checkedTile277 : Covered stripLeaf ⟨⟨4923437500000000,4943750000000000⟩,⟨-20000000000000,20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 277) (by decide +kernel)

theorem checkedTile285 : Covered stripLeaf ⟨⟨5085937500000000,5106250000000000⟩,⟨-20000000000000,20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 285) (by decide +kernel)

theorem checkedTile293 : Covered stripLeaf ⟨⟨5248437500000000,5268750000000000⟩,⟨-20000000000000,20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 293) (by decide +kernel)

theorem checkedTile301 : Covered stripLeaf ⟨⟨5410937500000000,5431250000000000⟩,⟨-20000000000000,20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 301) (by decide +kernel)

theorem checkedTile309 : Covered stripLeaf ⟨⟨5573437500000000,5593750000000000⟩,⟨-20000000000000,20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 309) (by decide +kernel)

theorem checkedTile317 : Covered stripLeaf ⟨⟨5735937500000000,5756250000000000⟩,⟨-20000000000000,20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 317) (by decide +kernel)

theorem checkedTile325 : Covered stripLeaf ⟨⟨5898437500000000,5918750000000000⟩,⟨-20000000000000,20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 325) (by decide +kernel)

theorem checkedTile333 : Covered lowerLeaf ⟨⟨5512500000000000,5675000000000000⟩,⟨-20000000000000,-20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 333) (by decide +kernel)

theorem checkedTile340 : Covered upperLeaf ⟨⟨5675000000000000,5837500000000000⟩,⟨20000000000000,20000000000000⟩⟩ :=
  Covered.tree (depth := 46) (code := tileCode 340) (by decide +kernel)

end ChemProofs.CPERecovery.Cert
