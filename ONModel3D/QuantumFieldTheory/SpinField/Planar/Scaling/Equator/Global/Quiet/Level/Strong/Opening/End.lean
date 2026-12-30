module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Algebra

/-! Reading a short endpoint block can be charged to a local frame.
Previously displayed blocks are grouped with the remote partner,
leaving only the specified condition in that frame. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x Ω : H} {A B C K L U X W P Q : VonNeumannAlgebra H} {ε : ℝ}

variable {D R Y Z N N' R' : VonNeumannAlgebra H}

theorem chain (v : Vacuum x) (hp : Approximable P)
    (hxd : X ≤ D) (hdr : D ≤ R) (hrp : Apart R P) :
    chargeAt x X R P = chargeAt x X D P + chargeAt x D R P :=
  (v.recovery.chain v.unit v.finite (adjoins x)).inclusion hxd hdr hrp hp

theorem endpoint (v : Vacuum x) (hp : Approximable P) (hy : Approximable Y)
    (hxp : Apart X P) (hn : N ≤ X) (hr : join X P ≤ R) (hry : Apart R Y) :
    chargeAt x X (join X Y) P ≤ chargeAt x N R Y := by
  have hxy := hry.mono ((le_join_left X P).trans hr) le_rfl
  have hpy := hry.mono ((le_join_right X P).trans hr) le_rfl
  rw [flip v hy hp hxy.symm hpy.symm hxp]
  exact chargeAt_le_of_interval v.unit hn hr hxy hry

theorem pair (v : Vacuum x) (hp : Approximable P)
    (hy : Approximable Y) (hz : Approximable Z)
    (hxp : Apart X P) (hc : C ≤ join (join X Y) Z)
    (hn : N ≤ X) (hr : join X P ≤ R) (hry : Apart R Y)
    (hn' : N' ≤ join X Y) (hr' : join (join X Y) P ≤ R') (hrz : Apart R' Z) :
    chargeAt x X C P ≤ chargeAt x N R Y + chargeAt x N' R' Z := by
  have hyp := (hry.mono ((le_join_right X P).trans hr) le_rfl).symm
  have hzp := (hrz.mono ((le_join_right (join X Y) P).trans hr') le_rfl).symm
  have he := hxp.join_left hyp
  refine (chargeAt_le_of_interval v.unit le_rfl hc hxp (he.join_left hzp)).trans ?_
  rw [chain v hp (le_join_left X Y) (le_join_left (join X Y) Z) (he.join_left hzp)]
  exact add_le_add (endpoint v hp hy hxp hn hr hry) (endpoint v hp hz he hn' hr' hrz)

/-- Compare a single readout with an endpoint record. The partner can
be enlarged on the physical net before using the matrix comparison. -/
theorem compare (v : Vacuum x) (hq : Apart Q P) (hxp : Apart X P)
    (hw : join X W ≤ Q) (h : Comparison x P Q C ε) :
    chargeAt x X (join X W) P ≤ chargeAt x X C P + ENNReal.ofReal ε :=
  (chargeAt_le_of_interval v.unit le_rfl hw hxp hq).trans (h.charge X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
