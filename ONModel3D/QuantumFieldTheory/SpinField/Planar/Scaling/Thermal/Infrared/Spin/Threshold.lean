module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin.Shift

/-! An angular lower bound for every vector in a lowering-invariant
sector with no energy below one. The spectrum need not be discrete. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open Stress.Insertion
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

/-- A sector closed under lowering, with a scalar floor of one. -/
structure Sector (W : Submodule ℝ (Space G Δ)) : Prop where
  low : ∀ {p : ℝ} {x}, p < 1 → x ∈ Band G Δ p → x ∈ W → x = 0
  lower : ∀ {p : ℝ} {x y i}, x ∈ Band G Δ p → x ∈ W → Lowers i x y → y ∈ W

variable {W : Submodule ℝ (Space G Δ)}

private theorem both_zero {a b : Space G Δ} (h : a + b = 0) (h' : a - b = 0) :
    a = 0 ∧ b = 0 := by
  obtain rfl := sub_eq_zero.mp h'
  rw [← two_smul ℝ] at h
  have hv := (smul_eq_zero.mp h).resolve_left two_ne_zero
  exact ⟨hv,hv⟩

private theorem lowest_of_zero {a : Fin 3 → Space G Δ}
    (h : ∀ i, Lowers i x (a i)) (h₀ : a 0 = 0) (h₁ : a 1 = 0) (h₂ : a 2 = 0) : Lowest x := by
  intro i f
  rw [← h i f]
  fin_cases i <;> simp [h₀,h₁,h₂]

private theorem Sector.cut (hW : Sector W) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (n : ℕ) {l : ℕ} (hn : p < (n:ℝ) + 1)
    (hf : Frequency l x y) (hp : p < (l:ℝ) + 1) (hx : x ∈ Band G Δ p) (hy : y ∈ Band G Δ p)
    (hu : x ∈ W) (hv : y ∈ W) : x = 0 ∧ y = 0 := by
  induction n generalizing x y l p with
  | zero =>
    rw [Nat.cast_zero,zero_add] at hn
    exact ⟨hW.low hn hx hu,hW.low hn hy hv⟩
  | succ n ih =>
    cases l with
    | zero =>
      rw [Nat.cast_zero,zero_add] at hp
      exact ⟨hW.low hp hx hu,hW.low hp hy hv⟩
    | succ l =>
      choose a ha ha' using band_lowers hc hb hx
      choose b hb₁ hb' using band_lowers hc hb hy
      have h₁ (i) := hW.lower hx hu (ha' i)
      have h₂ (i) := hW.lower hy hv (hb' i)
      obtain ⟨hl,hm,hr⟩ := hf.lower hc ha' hb'
      rw [Nat.cast_succ,add_sub_cancel_right] at hl
      rw [← Nat.cast_succ] at hr
      rw [Nat.cast_succ] at hn hp
      have hn' : p-1 < (n:ℝ)+1 := by linarith
      obtain ⟨hl₁,hl₂⟩ := ih hn' hl (by linarith only [hp])
        ((Band G Δ (p-1)).add_mem (ha 0) (hb₁ 1)) ((Band G Δ (p-1)).sub_mem (hb₁ 0) (ha 1))
        (W.add_mem (h₁ 0) (h₂ 1)) (W.sub_mem (h₂ 0) (h₁ 1))
      obtain ⟨hm₁,hm₂⟩ := ih hn' hm (by rw [Nat.cast_succ]; linarith only [hp])
        (ha 2) (hb₁ 2) (h₁ 2) (h₂ 2)
      obtain ⟨hr₁,hr₂⟩ := ih hn' hr (by simp only [Nat.cast_succ]; linarith only [hp])
        ((Band G Δ (p-1)).sub_mem (ha 0) (hb₁ 1)) ((Band G Δ (p-1)).add_mem (hb₁ 0) (ha 1))
        (W.sub_mem (h₁ 0) (h₂ 1)) (W.add_mem (h₂ 0) (h₁ 1))
      obtain ⟨ha₀,hb₁'⟩ := both_zero hl₁ hr₁
      obtain ⟨hb₀,ha₁⟩ := both_zero hr₂ hl₂
      exact hf.primary hc hb (by rw [Nat.cast_succ]; exact hp)
        (by rw [Nat.cast_succ]; exact le_add_of_nonneg_left (by positivity)) hx hy
        (lowest_of_zero ha' ha₀ ha₁ hm₁) (lowest_of_zero hb' hb₀ hb₁' hm₂)

/-- Full spin threshold after lowering, including scalar descendants. -/
theorem Sector.zero (hW : Sector W) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) {l : ℕ} (hf : Frequency l x y) (hp : p < (l:ℝ) + 1)
    (hx : x ∈ Band G Δ p) (hy : y ∈ Band G Δ p) (hu : x ∈ W) (hv : y ∈ W) :
    x = 0 ∧ y = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt p
  exact hW.cut hc hb n (by linarith) hf hp hx hy hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin
end
