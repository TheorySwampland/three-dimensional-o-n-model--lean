module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The moving probes detect the complete low part including all lower rates. A higher remainder invisible after cubic scaling can be discarded before applying the finite recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset Module
open scoped Topology Classical


variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : List ℝ} {x : ℕ → E} {g : I → E →ₗ[ℝ] ℝ}

theorem identify {r : ℝ} {d : ℕ} {f : I → ℕ → E →ₗ[ℝ] ℝ}
    (hr : 0 < r) (hd : 0 < d) (hl : ∀ c ∈ l, r⁻¹ ≤ c)
    (h : ∀ i, kill l (g i ∘ x) = 0)
    (hu : ∀ i y, Tendsto (fun n => f i n y) atTop (𝓝 (g i y)))
    (hn : ∀ i, ∀ᶠ n in atTop, ∀ y, (∀ j, g j y = 0) → f i n y = 0)
    (v : E)
    (ht : ∀ i, Tendsto (fun n => r^(d*n) * f i n (x (d*n))) atTop (𝓝 (g i v))) :
    ∀ i j, g i (x j) = (r⁻¹)^j * g i v := by
  let z (j : ℕ) := (r⁻¹)^j • v
  have hz (i) : kill (r⁻¹::l) (g i ∘ z) = 0 := by
    have he : diff r⁻¹ (g i ∘ z) = 0 := by
      funext j
      simp only [diff,Function.comp_apply,z,map_smul,pow_succ',smul_smul,sub_self,Pi.zero_apply]
    rw [kill,he,kill_zero]
  have hk (i) : kill (r⁻¹::l) (g i ∘ (x-z)) = 0 := by
    have he : g i ∘ (x-z) = g i ∘ x - g i ∘ z := by ext; simp
    rw [he,kill_sub,hz,sub_zero,kill,kill_diff,h i]
    funext n
    simp [diff]
  have hb (c) (hc : c ∈ r⁻¹::l) : r⁻¹ ≤ c := by
    rcases List.mem_cons.mp hc with rfl|hc
    · exact le_rfl
    exact hl _ hc
  have hs (i) : Tendsto (fun n => r^(d*n) * f i n ((x-z) (d*n))) atTop (𝓝 0) := by
    have hy := (ht i).sub (hu i v)
    rw [sub_self] at hy
    refine hy.congr fun n => ?_
    rw [Pi.sub_apply,map_sub,mul_sub]
    simp only [z,map_smul,smul_eq_mul,← mul_assoc,inv_pow,mul_inv_cancel₀ (pow_pos hr _).ne',one_mul]
  intro i j
  have he := exact_low hr hd hb hk hu hn hs i j
  rwa [Pi.sub_apply,map_sub,sub_eq_zero,show z j = (r⁻¹)^j • v from rfl,map_smul,smul_eq_mul] at he

theorem identify_with_tail {r : ℝ} {d : ℕ} {f : I → ℕ → E →ₗ[ℝ] ℝ}
    {a b : ℕ → E}
    (hr : 0 < r) (hd : 0 < d) (hl : ∀ c ∈ l, r⁻¹ ≤ c)
    (h : ∀ i, kill l (g i ∘ (a-b)) = 0)
    (hu : ∀ i y, Tendsto (fun n => f i n y) atTop (𝓝 (g i y)))
    (hn : ∀ i, ∀ᶠ n in atTop, ∀ y, (∀ j, g j y = 0) → f i n y = 0)
    (v : E)
    (ht : ∀ i, Tendsto (fun n => r^(d*n) * f i n (a (d*n))) atTop (𝓝 (g i v)))
    (ht' : ∀ i, Tendsto (fun n => r^(d*n) * f i n (b (d*n))) atTop (𝓝 0)) :
    ∀ i j, g i (a j) = (r⁻¹)^j * g i v + g i (b j) := by
  intro i j
  have he := identify hr hd hl h hu hn v (fun k => by
    simpa only [Pi.sub_apply,map_sub,mul_sub,sub_zero] using (ht k).sub (ht' k)) i j
  rwa [Pi.sub_apply,map_sub,sub_eq_iff_eq_add] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
