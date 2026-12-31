module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Collect

/-! Expand the original probabilities by the very same modes used in
the sweep. This identifies the changed term on an unmodified child
table with the final graph, for each exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset Reference
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Active Mode Fourier read site observable)
open Meet.Terminal (rule cell)
open scoped Classical

variable {A E Θ : Type} [Fintype A] [Fintype Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {t Δ C : ℝ} {K : Channel (width m) A}
    {P : Fourier m A Θ Δ C} {mark : Fin 2 → A → ℝ}

def symbol (mark : Fin 2 → A → ℝ) (s : Finset (Grid m)) (j : Fin s.card → Mode A)
    (w : Word A m) := ∏ x, read mark (w (site s x)) (j x)

theorem expand (hc : Meet.Mixing.Interior K) (hp : P.Realizes K mark t)
    (w : Word A m) (a : A) :
    (rule hc 0 w).mass a = ∑ θ, ∑ s : Active m t, ∑ j,
      P.coefficient a θ s.val j * symbol mark s.val j w := by
  let y : Site → A := fun i => if h : i ∈ box m then w ⟨i,h⟩ else a
  have hy (i : Grid m) : y i.val = w i := dite_eq_left i.property
  have he : w ∘ Meet.Terminal.cell hc = fun i => y i.val := funext fun i => (hy (Meet.Terminal.cell hc i)).symm
  rw [rule,he,hp.identity]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  simp only [observable,symbol,hy]

namespace Bundle

variable (b : Bundle A E m r t)

/-- The two arrays read the same exterior insertion, once on the
unchanged product and once with the distinguished letter replaced. -/
def Represents (mark : Fin 2 → A → ℝ) (i : Grid m) (x : A → E)
    (U V : Word A m → ℝ) (L : E →L[ℝ] ℝ) :=
  ∀ (s : Active m t) j, (∑ w, V w * symbol mark s.val j w) +
    ∑ w, U w * (b.sweep s j i).edit w x = L ((b.sweep s j i).output x)

theorem transfer (hc : Meet.Mixing.Interior K) (hp : P.Realizes K mark t)
    (i : Grid m) (x : A → E) (U V : Word A m → ℝ) (L : E →L[ℝ] ℝ)
    (h : b.Represents mark i x U V L) (a : A) :
    (∑ w, V w * (rule hc 0 w).mass a) + ∑ w, U w * b.edit P i w a x =
      L (b.release P i a x) := by
  have hs (θ : Θ) (s : Active m t) (j : Fin s.val.card → Mode A) :
      (∑ w, V w * (P.coefficient a θ s.val j * symbol mark s.val j w)) +
        ∑ w, U w * (P.coefficient a θ s.val j * (b.sweep s j i).edit w x) =
        P.coefficient a θ s.val j * L ((b.sweep s j i).output x) := by
    rw [← h s j,mul_add,mul_sum,mul_sum]
    exact congrArg₂ (· + ·) (sum_congr rfl fun w _ => mul_left_comm _ _ _)
      (sum_congr rfl fun w _ => mul_left_comm _ _ _)
  simp only [expand hc hp,edit,release,_root_.sum_apply,_root_.smul_apply,map_sum,
    map_smul,smul_eq_mul,mul_sum]
  conv_lhs => lhs; rw [sum_comm]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun θ _ => ?_
  conv_lhs => lhs; rw [sum_comm]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  conv_lhs => lhs; rw [sum_comm]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => hs θ s j

end Bundle
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
