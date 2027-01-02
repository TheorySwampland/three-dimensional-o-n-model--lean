module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Wall
import Mathlib.Tactic.Positivity

/-! Both kinds of factors obey one bound per unit of printed length. The marked factor carries the extra common error. -/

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

def limit (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :=
  max (2*K) (max 8 (price κ L H K))

theorem limit_one (κ : Type) [Fintype κ] (L : ℕ) (H K : ℝ) :
    1 ≤ limit κ L H K :=
  (by norm_num : (1:ℝ) ≤ 8).trans ((le_max_left ..).trans (le_max_right ..))

set_option maxHeartbeats 1000000 in
theorem slot_bound (hw : (b.scheme (form t)).Bounded L H) (hK : 1 ≤ K)
    (hM : 1 ≤ M) (he : 0 ≤ η)
    (hd : 0 ≤ δ) (hfee : δ*feeAt κ L H K ≤ 1)
    (hi : Initial b t ε j r f K δ) (hf : Controlled t ε j k f K M)
    (hg : ∀ w, Ready ε t j w → testNorm k 1 (g w) ≤ η)
    (z : Contact.Slot t) (hz : Suitable ε b.base b.inner b.outer t j z) :
    let a := M*feeAt κ L H K
    let B := limit κ L H K
    testNorm k a⁻¹ (fill b t f z) ≤ B^Cut.length z ∧
    testNorm k a⁻¹ (slots b t f g z) ≤ η*B^Cut.length z := by
  intro a B
  rcases z with w | ⟨i,l,x,y⟩
  · have h₀ := zero_le_one.trans hK
    have h₁ : M ≤ a := le_mul_of_one_le_right (zero_le_one.trans hM) (fee_ge_one L H hK)
    have ha := hM.trans h₁
    have hx : 2*K^(w.card+1) ≤ B^(w.card+1) := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*K) (le_max_left ..) _)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _))
        (pow_nonneg h₀ _)
    exact ⟨(Cut.Program.shrink ha (hi.source w hz) ((hf w hz).trans
        (mul_le_mul_of_nonneg_right h₁ (pow_nonneg h₀ _)))).trans hx,
      ((Cut.Program.contract _ ha).trans (hg w hz)).trans
        (le_mul_of_one_le_right he (one_le_pow₀ (limit_one ..)))⟩
  obtain ⟨hl,hv⟩ := hz
  have h₁ := (hi.stable hw hK hd hfee hl hv).1
  obtain ⟨hu,hh⟩ := wall_bound (g := g) (k := k) (hw i l hl) h₁ hK hM he
    (fun i j z => hf _ (hv i j z)) (fun i j z => hg _ (hv i j z))
  rw [Cut.length,pow_one]
  exact ⟨(hu x y).trans ((le_max_left ..).trans (le_max_right ..)),
    (hh x y).trans (mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_max_right ..)) he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
