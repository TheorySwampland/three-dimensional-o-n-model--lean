module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Crest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Exterior
import Mathlib.Tactic.NormNum

/-! Bound the unintegrated outgoing shell chain with the shifted exterior payment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

open Room

variable {N : Tuning κ} (ha : Ample F N F.bound) (hf : Fit F)

def shellSuccessor (v : Hulled × ℕ) := Frame.wrap (v.1,v.2+1)

theorem shellSuccessor_measurable : Measurable shellSuccessor :=
  Frame.measurable_wrap.comp (measurable_fst.prodMk ((measurable_snd).add_const 1))

include ha hf in
theorem wrap_funded (o : F.Tables) (t : Hulled) :
    Funded (F.read o shellSuccessor shellSuccessor_measurable) F.hulled t := by
  intro n
  have h := (line_out F.ratio_ge t.2 n).outward t.1
  have h' := h.mono (l := 2) (m := n) (E := 2 + n*9) (by decide) le_rfl
    (add_le_add_left (by norm_num : (1:ℝ) ≤ 2) _)
  exact charge ((h'.external (sixteen hf) F.cost_pos).mono
    F.ratio.property F.cost_pos ha.bounds.wrap)

include ha hf hx h₀ in
theorem wrap_series [FiniteDimensional ℝ J] (t : Hulled) :
    Sums (fun n => word D M π o u x (Frame.wrap (t,n)))
      (sumOf (fun n => word D M π o u x (Frame.wrap (t,n)))) := by
  apply sumOf_spec
  intro μ
  refine (summable_nat_add_iff 1).mp ?_
  exact (crest_series D M π hx h₀ shellSuccessor shellSuccessor_measurable F.hulled t
    (wrap_funded ha hf o t) μ).summable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
