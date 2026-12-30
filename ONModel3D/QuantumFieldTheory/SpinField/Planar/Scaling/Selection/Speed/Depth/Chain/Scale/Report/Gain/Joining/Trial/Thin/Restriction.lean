module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Rows

/-! Derive the thin outer-box estimate without any loss in the integral bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference StatisticalMechanics
open Recovery.Letter (Word)
open Reflect (slice partialField windowField)
open Reflect.Trial (Admissible payment payment_mono)
open Meet.Reading (project fiber)
open scoped Classical
open Thin

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {f : ∀ k, Word A k → ℝ}
    {L l m M r r' n n' R N : ℕ} {η : ℝ}

/-- Restrict to the original pair by averaging over a common extension.
The column on the small box determines this extension. -/
theorem Strong.thin (h : Strong p f L l r' n' N η)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (hN : R ≤ N) (hn : n ≤ n') (hr : r ≤ r') (hl : l ≤ m) (hL : 3*L ≤ m)
    (hi : n+m ≤ R) (ho : r+m ≤ n) (hw : n'+l ≤ N) : Strong p f L m r n R η := by
  intro D hD ξ hξ
  have hsub := Critical.Cut.box_subset hN
  have ha := inflate_admissible hp hh hsub hξ hr hl hi (by omega) hw
  refine le_trans ?_ (h D hD _ ha)
  rw [inflate_payment]
  refine payment_mono hξ.nonneg fun x z hx => ?_
  refine (comparison hp hsub x z (windowField f (3*L) n x - windowField f (3*L) n z)).trans ?_
  refine sum_le_sum fun v hv => ?_
  dsimp only [defect]
  rw [window_difference hsub f (show n+3*L ≤ R by omega) (show r+3*L ≤ n by omega)
    hn (hξ.outer x z hx) (mem_filter.mp hv).2]

theorem Large.thin (h : Large p f L M R η)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x)
    (hm : M*L^4 ≤ m) (hL : 3*L ≤ m)
    (hn : r+2*m+2*L ≤ n) (hr : n+m ≤ R) : Strong p f L m r n R η :=
  Strong.thin h hh hp (by omega) (by omega) (by omega) hm hL hr (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
