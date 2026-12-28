module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Window

/-! Control of the next time mark in a prefix-dependent small set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

variable {ν : Law} {V : Annulus} {N j v : ℕ} {p A : ℝ} {ε : ℝ}

private theorem balance {u t I P Z : ℝ≥0∞} {T G X η C δ : ℝ}
    (ht : t ≤ ENNReal.ofReal T) (hT : 0 < T) (hG : 0 < G) (hC : 0 ≤ C) (hX : 0 < X)
    (hη : 0 < η) (hδ : 0 < δ)
    (hi : u * I ≤ ENNReal.ofReal X) (hz : u * (t * Z) ≤ ENNReal.ofReal (δ * G))
    (hp : P ≤ ENNReal.ofReal η * I + ENNReal.ofReal C * Z) :
    u * (t^2 * P) ≤ ENNReal.ofReal (T^2 * η * X + T * C * (δ * G)) := by
  calc
    _ ≤ u * (t^2 * (ENNReal.ofReal η * I + ENNReal.ofReal C * Z)) := by gcongr
    _ = t^2 * ENNReal.ofReal η * (u * I) + t * ENNReal.ofReal C * (u * (t * Z)) := by ring
    _ ≤ ENNReal.ofReal T^2 * ENNReal.ofReal η * ENNReal.ofReal X +
        ENNReal.ofReal T * ENNReal.ofReal C * ENNReal.ofReal (δ*G) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (show 0 ≤ T^2*η by positivity),
        ENNReal.ofReal_mul (show 0 ≤ T^2 by positivity),ENNReal.ofReal_pow hT.le,
        ENNReal.ofReal_mul (show 0 ≤ T*C by positivity),ENNReal.ofReal_mul hT.le]

private theorem parameters {G D X C : ℝ} (hε : 0 < ε) (hG : 0 < G)
    (hD : 0 < D) (hX : 0 < X) (hC : 0 ≤ C) :
    (D * G)^2 * (ε / (2 * D^2 * X)) * X +
      D * G * C * (ε / (2 * D * (C+1)) * G) ≤ ε * G ^ 2 := by
  have hp : 0 < C+1 := by positivity
  calc
    _ ≤ (D * G)^2 * (ε / (2 * D^2 * X)) * X +
        D * G * (C+1) * (ε / (2 * D * (C+1)) * G) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
        (by positivity))
    _ = _ := by field_simp; ring

/-- A set read at the first mark with small average volume has small
occupation by the next mark. The endpoint sum is taken in the original
free box at both stages. -/
theorem small (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hr : ∀ v, Adaptive.Record ν p A v) (V : Annulus) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ B : (↥(box N) → ℝ) → Set ↥(box N), Seen B →
        (∀ r, ∀ x ∈ B r, x.val ∈ Contact.region V j) →
        average ν V j N B ≤ ENNReal.ofReal (δ * Contact.clock ν j) →
        ENNReal.ofReal (Contact.unit ν j) *
          part (graph N) (ends j) [mark V j] (mark V j) (ends j) B 1 ≤
            ENNReal.ofReal (ε * Contact.clock ν j ^ 2) := by
  let d := depth V
  let D := boost d
  let X := cap A d
  have hD : 0 < D := boost_pos _
  have hX : 0 < X := cap_pos hr _
  let η := ε / (2 * D^2 * X)
  have hη : 0 < η := by unfold η; positivity
  have hw := cut_window (by norm_num : (2:ℝ) < 4)
  obtain ⟨C,v₀,hC,H⟩ := settle hν hp hp' (le_rfl : 16 ≤ (16:ℕ)) (by norm_num : (4:ℝ) < 16)
    (zero_le_one.trans (hr 0).one) (Windows.single hw) hw (B₀ := 1) zero_le_one hη
  let δ := ε / (2 * D * (C+1))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (v₀+3)] with j hj
  let v := j+d
  have hv : 3 ≤ v := by unfold v; omega
  have hjv : j ≤ v := Nat.le_add_right _ _
  filter_upwards [fit hν (hr v) hv] with N hN
  obtain ⟨a,ha⟩ := hN
  intro B hB hs hz
  let M := medium hν v (chart a) ha.ready.intact.nonneg
  let φ : ↥(box N) → ℝ≥0∞ := M.mark (cut 2 4)
  let t := ENNReal.ofReal (Contact.clock ν v)
  let G := Contact.clock ν j
  let u := ENNReal.ofReal (Contact.unit ν j)
  let Ψ : ↥(box N) → Reading ↥(box N) := fun x r => M.size (B r) * leg (graph N) (ends j) x r
  let Z := mass (graph N) (ends j) [φ] Ψ 1
  have hq : (0 : ↥(box N) → ℝ) ≤ 1 := fun _ => zero_le_one
  have hφ : mark V j ≤ (fun x => t * φ x) ∧ (fun x => t * φ x) ≤ tile V j N :=
    window_sandwich hν V j a
  have hZ : u * (t * Z) ≤ ENNReal.ofReal (δ * G) := by
    refine le_trans ?_ hz
    apply mul_le_mul_right
    unfold Z
    rw [← first_scale]
    refine (mass_under _ hq (.cons hφ.2 .nil)).trans (mass_mono _ hq ?_)
    exact fun x r _ _ => mul_le_mul_left (size_le hν a hjv (B r)) _
  have hP : part (graph N) (ends j) [φ] φ (ends j) B 1 ≤
      ENNReal.ofReal η * inflow (chart a) v (ends j) + ENNReal.ofReal C * Z :=
    H (chart a) v ha (by omega) (ends j) (ends j) (end_panel a hjv) B hB
      (fun r x hx => mark_ball a (hs r x hx))
  have hG : 0 < G := Contact.clock_pos hν _
  refine (mul_le_mul_right (two_under (graph N) hq (B := B) (τ := ends j) (σ := ends j) hφ.1) u).trans ?_
  rw [two_scale _ hq hB]
  refine (balance (ENNReal.ofReal_le_ofReal (clock_le hν j d)) (mul_pos hD hG)
    hG hC hX hη hδ (budget hν hr j d a) hZ hP).trans (ENNReal.ofReal_le_ofReal ?_)
  exact parameters hε hG hD hX hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
