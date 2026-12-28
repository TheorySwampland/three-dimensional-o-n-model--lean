module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Dark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Remote.Return

/-! Control visits to a prefix-dependent set on paths from a
local window to the active vertex. Its light part is priced directly
and the dark part has a small deterministic volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Height.Wave (Space)
open Long.Cone.State (Window)
open Long.Cone.Calm (Chosen)
open Long.Cone.Order hiding medium media active source
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A η : ℝ}
  {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}

/-- The estimate for chosen sets, from a local window to the active vertex. -/
theorem chosen_back_of_fit (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hp' : p < 3) (hA : 0 ≤ A) (hj : Harmonic.Limit.Joint ν η atTop v) (hu : 𝒰 ≤ atTop)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hS : ∀ i, (S i).Ready M (v i))
    (hfit : ∀ᶠ i in 𝒰, Fit ν p A M (S i) (v i)) {f : Space → ℝ} (hf : Window f ρ) :
    Chosen 𝒰 (media hν v S fun i => (hS i).nonneg) ρ
      (fun i => (media hν v S (fun i => (hS i).nonneg) i).raw f)
        (source hν v S fun i => (hS i).nonneg) := by
  intro l φ hl hφ ε hε
  obtain ⟨B,hB,hb⟩ := Long.Cone.Order.Window.bounded hf
  let e : ℝ≥0∞ := min ε 1/3
  have he : e ≠ 0 := ENNReal.div_ne_zero.mpr ⟨(lt_min (pos_iff_ne_zero.mpr hε) one_pos).ne',by simp⟩
  have he' : e ≠ ⊤ := (ENNReal.div_lt_top (min_lt_of_right_lt ENNReal.one_lt_top).ne (by simp)).ne
  have h₀ := ENNReal.toReal_pos he he'
  obtain ⟨w,v₁,hw,hd⟩ := dark_part (p := p) (A := A) hν hp hp' hM hρ hA hl hφ hB.le h₀
  obtain ⟨C,v₂,hC,hc⟩ := settle_far (p := p) (A := A) hν hp hp' hM hρ hA hl hφ hB.le hw h₀
  refine ⟨e/(ENNReal.ofReal C+1),ENNReal.div_ne_zero.mpr ⟨he,by simp⟩,?_⟩
  filter_upwards [hfit,hu (hj.grows.eventually
    (eventually_ge_atTop (max v₁ v₂)))] with i hfit h₃ B' hB' hball hm
  have hq := (hS i).nonneg
  have hσ := Arrival.raw_panel (S := S i) (v := v i) hρ hf hb
  let P (r : (S i).I → ℝ) : Set (S i).I := B' r ∩ light ν (S i) (v i) ρ w
  have hP : Seen P := fun y => (hB' y).inter (MeasurableSet.const _)
  have g₁ := hc (S i) (v i) hfit ((le_max_right _ _).trans h₃) _ hσ P hP fun r x hx => hx.2
  have g₂ := hd (S i) (v i) hfit ((le_max_left _ _).trans h₃) _ hσ
  have g₃ : Long.Cone.Order.mass (S i).graph ((media hν v S (fun i => (hS i).nonneg) i).raw f)
      (l.map (media hν v S (fun i => (hS i).nonneg) i).mark : List ((S i).I → ℝ≥0∞))
        (fun u r => (medium hν (v i) (S i) hq).size (P r) *
          leg (S i).graph (fun x => ENNReal.ofReal (active (v i) (S i) x)) u r) (S i).q ≤
      e/(ENNReal.ofReal C+1) := by
    refine (mass_mono (S i).graph hq fun u r _ _ => ?_).trans hm
    exact mul_le_mul' (Long.Cone.Calm.size_mono _ Set.inter_subset_left) le_rfl
  refine (Long.Cone.Calm.part_cover (S i).graph hq (P := P) (Q := fun _ => dark ν (S i) (v i) ρ w) hP fun r x hx => ?_).trans ?_
  · by_cases hx' : x ∈ light ν (S i) (v i) ρ w
    · exact .inl ⟨hx,hx'⟩
    · exact .inr ⟨mem_ball.mpr (hball r x hx),hx'⟩
  refine (add_le_add g₁ g₂).trans ?_
  rw [ENNReal.ofReal_toReal he']
  have g₄ : ENNReal.ofReal C * (e/(ENNReal.ofReal C+1)) ≤ e := by
    rw [mul_comm]
    exact (mul_le_mul' le_rfl le_self_add).trans (ENNReal.div_mul_cancel (by simp) (by simp)).le
  calc _ ≤ e + e + e := add_le_add (add_le_add le_rfl ((mul_le_mul' le_rfl g₃).trans g₄)) le_rfl
    _ = min ε 1 := ENNReal.add_thirds _
    _ ≤ ε := min_le_left _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
