module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Wire

/-! Fixed ring geometry, bounded moving doses, and the common cap in
`temperature/window.md`. The mass is read from a homogeneous system
at the temperature used in the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring

open Filter

/-- Inputs from the two magnetic windows and the wired ring.
The pairing uses the lattice length `n`, while the wired harmonics
use the integer radius `R`. The moment and transfer constants are
specified separately to allow the same constants at several widths. -/
structure Window (β : ℝ) (m : ℝ → ℝ) (B K : ℕ) (M A : ℝ) where
  pair : ℕ → ℝ → ℝ
  first : ℕ → ℝ → ℝ
  fourth : ℕ → ℝ → ℝ
  collar : 8 < B
  size : 256 ≤ K
  moment_pos : 0 < M
  transfer_pos : 0 < A
  mono : ∀ n, Fits B K n → MonotoneOn (pair n) (Set.Icc (β / 2) β)
  wire : ∀ n, Fits B K n → ∀ b ∈ Set.Icc (β / 2) β,
    Wire M (pair n b) (first (radius B K n) b) (fourth (radius B K n) b)
  transfer : ∀ R, 1 ≤ R → ∀ b ∈ Set.Icc (β / 2) β,
    first R b ≤ A * patches K * Real.exp (-((K : ℝ) - 21) * R * m b)

namespace Window

variable {β M A : ℝ} {m : ℝ → ℝ} {B K : ℕ} {T : ℕ → ℝ} {u : ℕ → ℕ}
  (w : Window β m B K M A)

/-- The fixed-dose, unwired pairing along the original realizing sequence. -/
def pairing (T : ℕ → ℝ) (u : ℕ → ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  w.pair (u i) (temperature β T (u i) q)

/-- In the admissible band, the weakest graph gives a lower comparison.
Both harmonic readings and the mass bound refer to the actual temperature. -/
theorem eventually_compare (hβ : 0 < β) (hu : Tendsto u atTop atTop)
    (hT : Tendsto (fun i => T (u i)) atTop atTop) (Q : ℝ) :
    ∀ᶠ i in atTop, ∀ q ∈ Set.Icc 0 Q,
      w.pairing T u Q i ≤ w.pairing T u q i ∧
      Wire M (w.pairing T u q i)
        (w.first (radius B K (u i)) (temperature β T (u i) q))
        (w.fourth (radius B K (u i)) (temperature β T (u i) q)) ∧
      w.pairing T u q i ≤ M * (A * patches K) ^ 4 *
        Real.exp (-(4 * ((K : ℝ) - 21)) * radius B K (u i) * m (temperature β T (u i) q)) := by
  filter_upwards [hu.eventually (eventually_fits w.collar w.size), eventually_band hβ hT Q]
    with i hfit ht
  intro q hq
  obtain ⟨hlo, hle, hhi⟩ := ht q hq
  have hb : temperature β T (u i) q ∈ Set.Icc (β / 2) β := ⟨hlo.trans hle, hhi⟩
  have hw := w.wire _ hfit _ hb
  exact ⟨w.mono _ hfit ⟨hlo, hle.trans hhi⟩ hb hle, hw,
    hw.pairing_le_exp w.moment_pos.le (w.transfer _ hfit.radius_pos _ hb)⟩

variable {ι : Type*} {l : Filter ι} [l.NeBot] {j : ι → ℕ} {c d : ℝ}

include w in
private theorem prefactor_pos : 0 < M * (A * patches K) ^ 4 := by
  have hM := w.moment_pos
  have hA := w.transfer_pos
  unfold patches
  positivity

include w in
private theorem exponent_pos : 0 < 4 * ((K : ℝ) - 21) := by
  have hk : (256 : ℝ) ≤ K := by exact_mod_cast w.size
  linarith

/-- Te7 at fixed geometry, including the choice `K = 256` in (7).
The same lower constant and scaling exponent work for all fixed doses.
Convergence of the thermal unit is needed only along this realization. -/
theorem capped (hβ : 0 < β) (hu : Tendsto u atTop atTop)
    (hT : Tendsto (fun i => T (u i)) atTop atTop)
    (hj : Tendsto j l atTop) (hc : 0 < c)
    (hwall : ∀ Q > 0, Wall l j (c * inner B K ^ d) (w.pairing T u Q)) :
    Capped β T m u := by
  have hL := mul_pos hc (Real.rpow_pos_of_pos (inner_pos w.collar w.size) d)
  refine capped_of_ring (E := w.pairing T u) hu (half_pos hL) w.prefactor_pos
    w.exponent_pos (width_pos w.collar w.size) ?_ ?_
  · intro Q hQ
    obtain ⟨a, ha, ht⟩ := (hwall Q hQ).limit hj
    exact (ht.eventually_const_lt ((half_lt_self hL).trans_le ha)).mono fun _ hi => hi.le
  · intro Q hQ
    exact (w.eventually_compare hβ hu hT Q).mono fun _ hi => (hi Q ⟨hQ.le, le_rfl⟩).2.2

/-- The three estimates of (4) before expanding the geometric factors.
The only wall input is at the largest dose `Q`. In particular the auxiliary
filter carries no further assertion at the moving doses. -/
theorem moving (hβ : 0 < β) (hu : Tendsto u atTop atTop)
    (hT : Tendsto (fun i => T (u i)) atTop atTop)
    (hj : Tendsto j l atTop) (hc : 0 < c) {Q : ℝ}
    (hwall : Wall l j (c * inner B K ^ d) (w.pairing T u Q))
    {q : ℕ → ℝ} (hq : ∀ᶠ i in atTop, q i ∈ Set.Icc 0 Q)
    (hm : IsBoundedUnder (· ≥ ·) atTop (fun i => rate β T m (u i) (q i))) :
    c * inner B K ^ d / M ≤
      liminf (fun i => w.fourth (radius B K (u i)) (temperature β T (u i) (q i))) atTop ∧
    (c * inner B K ^ d / M) ^ (1 / 4 : ℝ) ≤
      liminf (fun i => w.first (radius B K (u i)) (temperature β T (u i) (q i))) atTop ∧
    limsup (fun i => rate β T m (u i) (q i)) atTop ≤
      Real.log (M * (A * patches K) ^ 4 / (c * inner B K ^ d)) /
        (4 * ((K : ℝ) - 21) * width B K) := by
  have hL := mul_pos hc (Real.rpow_pos_of_pos (inner_pos w.collar w.size) d)
  have hcomp := w.eventually_compare hβ hu hT Q
  have hread := (hcomp.and hq).mono fun i hi => hi.1 (q i) hi.2
  have hw := hread.mono fun _ hi => hi.2.1
  have htest (x : ℝ) (hx : x < c * inner B K ^ d) :
      ∀ᶠ i in atTop, x < w.pairing T u (q i) i := by
    have hl := hwall.eventually_lower hj (hcomp.mono fun _ hi q hq => (hi q hq).1) hx
    exact (hl.and hq).mono fun i hi => hi.1 (q i) hi.2
  obtain ⟨hfourth, hfirst⟩ := Wire.harmonic_liminf hw w.moment_pos hL htest
  refine ⟨hfourth, hfirst, ?_⟩
  have hb := isBoundedUnder_of_eventually_le
    (hw.mono fun _ hi => hi.pairing_le_moment w.moment_pos.le)
  have hlow := hwall.le_liminf hj (hread.mono fun _ hi => hi.1) hb
  exact limsup_rate_le hu hL w.prefactor_pos w.exponent_pos (width_pos w.collar w.size)
    (isBoundedUnder_of_eventually_ge ((htest 0 hL).mono fun _ hi => hi.le)) hlow
    (hread.mono fun _ hi => hi.2.2) hm

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring
