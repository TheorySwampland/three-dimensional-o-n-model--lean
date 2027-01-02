module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Moment

/-! Recover every required coefficient after the graph is assembled. There is only one inverse-radius loss at the requested order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ α β : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k s : ℕ} {H K M ε δ c K' : ℝ}
    {r : Realization b t} {f g : Words t → Direction}
open Meet.Graph (Entries)
open Cut.Wall (feeAt fee_ge_one)
variable {η W₀ : ℝ}

theorem coefficient (hw : (b.scheme (form t)).Bounded L H) (hK : 1 ≤ K)
    (hM : 1 ≤ M) (he : 0 ≤ η)
    (hd : 0 ≤ δ) (hfee : δ*feeAt κ L H K ≤ 1)
    (hi : Initial b t ε j r f K δ) (hf : Controlled t ε j k f K M)
    (hg : ∀ w, Ready ε t j w → testNorm k 1 (g w) ≤ η)
    (hv : Valid b t ε j)
    (hp : (code b t).Paid (F.size t) (2*limit κ L H K) W₀)
    {i : ℕ} (hi' : i ≤ k) :
    |coeff i (differential b t f g)| ≤ (M*feeAt κ L H K)^k*(η*exp (W₀*F.size t)) := by
  let a := M*feeAt κ L H K
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hM (fee_ge_one L H hK)
  have hb := terms_bound (u := fill b t f) (v := slots b t f g) (a := a⁻¹)
    (k := k) hp (limit_one ..) he fun u z hz =>
    slot_bound hw hK hM he hd hfee hi hf hg z (hv u z hz)
  have hh := Refine.recover_radius (inv_pos.mpr (zero_lt_one.trans_le ha))
    (inv_le_one_of_one_le₀ ha) k (differential b t f g)
  rw [inv_inv] at hh
  have hc : |coeff i (differential b t f g)| ≤ testNorm k 1 (differential b t f g) := by
    simpa only [realNorm_eq,abs_one,one_pow,mul_one] using
      coeff_le_radius realNorm k 1 hi' (differential b t f g)
  exact (hc.trans hh).trans (mul_le_mul_of_nonneg_left hb (pow_nonneg (zero_le_one.trans ha) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
