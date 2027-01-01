module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Level

/-! Fixed jet directions read the observed column by the sum of
the direct observations at every level, without period drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Filter Module
open Slot (Room Placement)
open Letter.Period Letter.Period.Magnetic.Germ
open Change (localColumn array power)
open scoped Matrix

section

variable {R J ι : Type} [Fintype ι] [DecidableEq ι] [CommRing J] [CommRing R]
    [Algebra ℝ R] [Algebra ℝ J]

abbrev Reading (R J : Type) [CommRing R] [CommRing J] [Algebra ℝ R] [Algebra ℝ J] :=
  R →ₐ[ℝ] J

def applyTo (π : R →ₐ[ℝ] J) (A : Matrix ι ι R) := π.toRingHom.mapMatrix A

theorem project_power (π : R →ₐ[ℝ] J) {A : Matrix ι ι R} {T : ι → J}
    (hT : applyTo π A *ᵥ T = T) (n : ℕ) {v w : ι → R}
    (he : ∀ i, v i = ∑ j, w j * (A ^ n) j i) : row π T v = row π T w := by
  have hr := Letter.Period.Mark.row π.toRingHom (B := R)
    (u := v) (w := w) (A := A ^ n) he T
  rw [stable π (A := A) hT n] at hr
  exact hr

end

section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [CommRing J] [Algebra ℝ J]
variable (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient Z M) J) {T : ι → J}

set_option maxHeartbeats 1400000 in
theorem row_power {L : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} (hL : AnalyticAt ℝ L 0)
    (hA : AnalyticAt ℝ A 0) (hT : applyTo (R := Separated.Quotient Z M) (J := J) π (array Z M A) *ᵥ T = T) (n : ℕ) :
    row (R := Separated.Quotient Z M) (J := J) π T (fun i => sample Z M (fun z => L z ((A z ^ n) (Pi.single i 1)))) =
      row (R := Separated.Quotient Z M) (J := J) π T (fun i => sample Z M (fun z => L z (Pi.single i 1))) := by
  let v i := sample Z M (fun z => L z ((A z ^ n) (Pi.single i 1)))
  let w i := sample Z M (fun z => L z (Pi.single i 1))
  have he (i) : v i = ∑ j, w j * (array Z M A ^ n) j i := by
    rw [← Arc.powers Z M hA]
    exact Arc.row_mul Z M hL (hA.pow n) i
  refine project_power (R := Separated.Quotient Z M) (J := J) (ι := ι) π (T := T) (A := array Z M A)
    (v := v) (w := w) ?_ n he
  assumption

end

variable {κ τ J : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable τ N r o V) {u : Wide} {q : ℝ}
    (h : Room F q u (F.ratio.val^3)) (p : Placement F q)
    (S : (τ → ℝ) →L[ℝ] κ → ℝ) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)

def direct (O : Family) (n : ℕ) (j : Fin r) :=
  sample Z M (fun z => level s h p S x O n z (Pi.single j 1))

def localRead (O : Family) (j : Fin r) :=
  sample Z M (fun z => Mark.observe h o x O z (localColumn s h p S (x z) (Pi.single j 1)))

variable {s x} (d : s.PeriodData)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (π : Reading (Separated.Quotient Z M) J) {T : Fin r → J}

def moving (s : F.Solvable τ N r o V) (h : Room F q u (F.ratio.val^3))
    (p : Placement F q) (S : (τ → ℝ) →L[ℝ] κ → ℝ)
    (x : (Fin r → ℝ) → Table.Map F.Tone) (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (O : Family) (n : ℕ) (j : Fin r) :=
  sample Z M (fun z => level s h p S x O n z ((power s u (x z) ^ (n+1)) (Pi.single j 1)))

include d hx h₀ in
set_option maxHeartbeats 1000000 in
theorem moving_sum (O : Family) (j : Fin r) (ν : Dual ℝ (Separated.Quotient Z M)) :
    HasSum (fun n => ν (moving s h p S x Z M O n j)) (ν (localRead s h p S x Z M O j)) := by
  have hc := Chart.analytic_comp (analyticAt_const (v := p.column u))
    ((Change.lift_analytic s u S).comp_of_eq hx h₀)
  have hL := (Slot.pairing_analytic h.fit.one h.upper u O o _).comp hx
  have ha := (Change.power_analytic u d).comp_of_eq hx h₀
  have hs : |(1/2:ℝ)| * ‖(power s u ∘ x) 0‖ < 1 := by
    rw [Function.comp_apply,h₀]
    exact Change.power_small u d
  exact Change.sample_arms h Z M hc ha hs hL (Pi.single j 1) ν

include d hx h₀ in
set_option maxHeartbeats 1000000 in
theorem moving_read (O : Family) (μ : Dual ℝ J) :
    HasSum (fun n => μ (row (R := Separated.Quotient Z M) (J := J) π T (moving s h p S x Z M O n)))
      (μ (row (R := Separated.Quotient Z M) (J := J) π T (localRead s h p S x Z M O))) := by
  have hr := row_sum (ι := Fin r) (R := Separated.Quotient Z M) (J := J) π T
    (p := moving s h p S x Z M O) (q := localRead s h p S x Z M O)
    (moving_sum h p S Z M d hx h₀ O) μ
  assumption

include d hx h₀ in
set_option maxHeartbeats 1800000 in
theorem direct_sum (hT : applyTo (R := Separated.Quotient Z M) (J := J) π (array Z M (power s u ∘ x)) *ᵥ T = T)
    (O : Family) (μ : Dual ℝ J) :
    HasSum (fun n => μ (row (R := Separated.Quotient Z M) (J := J) π T (direct s h p S x Z M O n)))
      (μ (row (R := Separated.Quotient Z M) (J := J) π T (localRead s h p S x Z M O))) := by
  have ha := (Change.power_analytic u d).comp_of_eq hx h₀
  have hr := moving_read h p S Z M d hx h₀ π (T := T) O μ
  have hb (n : ℕ) : row (R := Separated.Quotient Z M) (J := J) π T (moving s h p S x Z M O n) =
      row (R := Separated.Quotient Z M) (J := J) π T (direct s h p S x Z M O n) := by
    refine row_power Z M (ι := Fin r) (J := J) π (T := T) (A := power s u ∘ x)
      (L := level s h p S x O n) (level_analytic s h p S hx h₀ O n) ha ?_ (n+1)
    assumption
  simp only [hb] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
