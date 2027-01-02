module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Accuracy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Substitute one complete site sum per ready word. The desired graph precision, including its physical layer weight, fixes a word precision before choosing the common depth. -/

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
open Critical Reference
open Meet (window depth PositiveScale)
open Meet.Weight (Room)
open Density.Transfer (extent)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X}
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {R : ℕ → F.Tone → ℝ}
    {U : ℤ → Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {T : ℕ → List Signal.Mark → Profile.Panel A}
    {b₀ D n : ℕ} {C₀ C₁ : ℝ}
local notation "p₀" => Profile.sample T U
local notation "p₁" => Contact.probe b p₀
local notation "G" => Short.read b.unit b.base b.left b.right p₀

theorem replace_eq (g : Words t → Direction) (i : ℕ) :
    (∑ d ∈ box n, coeff i (site U V T b s j t x y d)) -
      coeff i (differential b t (p₁ s j t x) g) =
      coeff i (differential b t (p₁ s j t x)
        (fun u => (∑ d ∈ box n, source U V T b s j t x y d u) - g u)) := by
  unfold site
  rw [← map_sum,← map_sum,← map_sub,← map_sub]
  refine congrArg (coeff i) (congrArg (differential b t (p₁ s j t x)) ?_)
  funext u
  rw [Pi.sub_apply,Finset.sum_apply]

set_option maxHeartbeats 1600000 in
theorem Terminal.replace (h : Terminal l w N U V T F b b₀)
    (hw : PositiveScale l w) (hF : 1 ≤ F.cost)
    (ha : Accurate l w F b p₀ ε) (k B M : ℕ) :
    ∃ E L : ℕ, ∀ᶠ D in atTop, ∀ᶠ s in l,
      let j := depth w D s
      ∃ n : ℕ, extent b₀ j ≤ n ∧ n ≤ extent L j ∧
      ∀ t, F.size t ≤ B*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∀ g : Words t → Direction, (∀ u, Ready ε t j u →
        testNorm k 1 ((∑ d ∈ box n, source U V T b s j t x y d u) - g u) ≤ w s^E) →
      ∀ i ≤ k, ∀ η ≥ (0:ℝ),
        |(Layer.load F η t)⁻¹ * fderiv ℝ (fun z => coeff (i+1) (G s (N s) t z)) x y -
          (Layer.load F η t)⁻¹ * coeff i (differential b t (p₁ s j t x) g)| ≤ w s^M := by
  obtain ⟨R,hR⟩ := Whitney.absorb hw |log (Flow.markPrice F.ratio.val)| B M
  obtain ⟨L,hL⟩ := h k B (R+1)
  obtain ⟨E,hE⟩ := ha k B (R+1)
  refine ⟨E,L,?_⟩
  filter_upwards [hL,hE] with D hd he
  filter_upwards [hd,he,hR,hw.pos,hw.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with s hsum hacc hprice hp hu j
  obtain ⟨n,hn,hn',hh⟩ := hsum
  refine ⟨n,hn,hn',fun t ht x y hx hy g hg i hi η hη => ?_⟩
  have h₁ := hh t ht x y hx hy i hi
  have h₂ := hacc t ht x hx (fun u => (∑ d ∈ box n, source U V T b s j t x y d u)-g u) hg i hi
  rw [← replace_eq] at h₂
  have h₃ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_sub_cancel,pow_succ] at h₃
  have h₄ : w s^R*w s+w s^R*w s ≤ w s^R := by
    linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le R)]
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (Layer.load_pos ..))]
  exact (mul_le_mul (Layer.inverse_bound hF hη t) (h₃.trans h₄)
    (abs_nonneg _) (exp_pos _).le).trans
    (hprice _ (mul_le_mul_of_nonneg_left ht (abs_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
