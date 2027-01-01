module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Period

/-! A terminal insertion is precisely the unit-sphere reading of
the local column. The vacuum term cancels after combining the
directions, without imposing cancellation on individual arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open Module
open Flow.Room (Terminal focus)
open Mark (Trace)
open Change (array power)
open scoped Matrix

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {o : F.Tables} {r : ℕ}
    (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient Z M) J) (T : Fin r → J)

def atPlace (E : F.Quantity o (Frame.Place r)) (a : Family × Sphere) :=
  row (R := Separated.Quotient Z M) (J := J) π T (fun j => read o u x Z M E (a.1,a.2,j))

variable {τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {V : Family → ℝ} {s : F.Solvable τ N r o V} {S : (τ → ℝ) →L[ℝ] κ → ℝ}
    {u x T} {q : ℝ} (d : s.PeriodData)
    (h : Slot.Room F q u (F.ratio.val^3)) (p : Slot.Placement F q)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

local notation "R₀" => Trace.diagram (Trace.jet Z M) o u x

include d hx h₀ in
set_option maxHeartbeats 1200000 in
theorem insertion (hS : s.spread = Frame.array S) (hm : Moved F R₀)
    (hT : applyTo (R := Separated.Quotient Z M) (J := J) π (array Z M (power s u ∘ x)) *ᵥ T = T)
    (hv : row (R := Separated.Quotient Z M) (J := J) π T (localRead s h p S x Z M vacant) = 0)
    {a : Family × Sphere} (ha : Terminal F F.bound a) :
    atPlace u x Z M π T (F.insert (F.charge s.column rfl) rfl) a =
      row (R := Separated.Quotient Z M) (J := J) π T (localRead s h p S x Z M (focus a.2 a.1)) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro μ
  rw [map_sub,sub_eq_zero]
  let b (n : ℕ) (j : Fin r) := direct s h p S x Z M (focus a.2 a.1) n j -
    R₀ a.1 * direct s h p S x Z M vacant n j
  let e j := read o u x Z M (F.insert (F.charge s.column rfl) rfl) (a.1,a.2,j)
  have hb (j) (ν : Dual ℝ (Separated.Quotient Z M)) :
      HasSum (fun n => ν (b n j)) (ν (e j)) := by
    refine (insert_sum (F.charge s.column rfl) rfl Z M hx h₀ (a.1,a.2,j) ν).congr_fun fun n => ?_
    exact congrArg ν (sphere_term h p hx h₀ Z M hS hm ha j n).symm
  have hl := direct_sum h p S Z M d hx h₀ π hT (focus a.2 a.1) μ
  have hr := direct_sum h p S Z M d hx h₀ π hT vacant
    (μ.comp (LinearMap.mulLeft ℝ (π (R₀ a.1))))
  rw [hv,map_zero] at hr
  have hh := hl.sub hr
  rw [sub_zero] at hh
  refine (row_sum (R := Separated.Quotient Z M) (J := J) π T (p := b) (q := e) hb μ).unique (hh.congr_fun fun n => ?_)
  unfold b
  rw [row_diff,map_sub]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
