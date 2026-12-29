module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Rapidity.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rapidity.Integer
import Mathlib.Tactic.Positivity

/-! The four filtered axial charts agree on the integer grid to a uniform exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp.Rapidity

open Set Filter MeasureTheory
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open NonGaussian (betaChi)

variable {ν : Grid.Law} {t j : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : Spectrum.Layer ν 0 H}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] {A B : List Spectrum.Letter} {e d : Bool} {R s : ℝ}
    {H' K' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [TopologicalSpace K'] [CompactSpace K'] [T2Space K'] [MeasurableSpace K'] [BorelSpace K']
    {M : Spectrum.Layer ν 1 H'} (J : Spectrum.Joint L K) (J' : Spectrum.Joint M K')

private def gridSite (e d : Bool) (m n : ℕ) : Site :=
  signed e (Spectrum.along 0 m) + signed d (Spectrum.along 1 n)

private theorem grid_coordinates (e d : Bool) (m n N : ℕ) :
    let v := signed e (gridSite e d m n)
    let w := signed d (gridSite e d m n)
    v 0 = m ∧ w 1 = n ∧ v 2 = 0 ∧ w 2 = 0 ∧ signed e v = signed d w ∧
      (v 1:ℂ)/N = turn e (turn d ((n:ℂ)/N)) ∧
      (w 0:ℂ)/N = turn e (turn d ((m:ℂ)/N)) := by
  cases e <;> cases d <;> simp [gridSite,Spectrum.along,neg_div]

theorem Panel.sample {t : Fin 3} {L₀ : Spectrum.Layer ν t H}
    (p : Panel L₀ A B e) (J₀ : Spectrum.Joint L₀ K)
    (htj : t ≠ j) (ht2 : t ≠ 2) (hj2 : j ≠ 2) (hR : 1 ≤ R)
    (hj : J₀.Axial j) (h2 : J₀.Axial 2) (k : ℝ)
    {N : ℕ} (hm : p.margin ≤ N) (hN : 0 < N) {v : Site}
    (hv : (N:ℤ) ≤ v t) (hk : v 2 = 0) :
    ‖p.chart J₀ hR hj h2 k N ((v t:ℂ)/N) ((v j:ℂ)/N) -
      inner ℂ p.x (L₀.step (v-Spectrum.along t p.margin) (p.filtered J₀ k))‖ ≤
        p.budget * Real.exp (-(R^(-(1/4:ℝ)))*(N:ℝ)) := by
  refine (integer (J₀.cut htj ht2 hj2 hR hj h2) hR htj ht2 p.x (p.filtered J₀ k)
    hm hN hv hk).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (p.filtered_norm J₀ k) (norm_nonneg _)) (Real.exp_pos _).le

theorem consistent (p : ∀ e : Bool, Panel L A B e) (q : ∀ d : Bool, Panel M A B d)
    (hR : 1 ≤ R) (hj : J.Axial 1) (h2 : J.Axial 2)
    (hj' : J'.Axial 0) (h2' : J'.Axial 2) (k : ℝ)
    {C : ℝ} (hC : 0 < C) (hb : ∀ e d, (p e).budget + (q d).budget ≤ C)
    {N : ℕ} (hN : 0 < N) (hp : ∀ e, (p e).margin ≤ N) (hq : ∀ d, (q d).margin ≤ N) :
    Consistent (R^(-(1/4:ℝ))) N (fun e => (p e).scaled J hR hj h2 k C N)
      (fun d => (q d).scaled J' hR hj' h2' k C N) := by
  intro e d m n hm hn
  let v := signed e (gridSite e d m n)
  let w := signed d (gridSite e d m n)
  obtain ⟨hv,hw,hv2,hw2,hvw,hy,hx⟩ := grid_coordinates e d m n N
  have hv₀ : (N:ℤ) ≤ v 0 := by rw [show v 0 = _ from hv]; exact_mod_cast hm
  have hw₁ : (N:ℤ) ≤ w 1 := by rw [show w 1 = _ from hw]; exact_mod_cast hn
  have hc := read_eq J J' (by decide) (by decide) (p e).read (q d).read
    ((Int.ofNat_le.mpr (hp e)).trans hv₀) ((Int.ofNat_le.mpr (hq d)).trans hw₁) hvw k
  have hl := (p e).sample J (by decide : (0:Fin 3) ≠ 1) (by decide) (by decide)
    hR hj h2 k (hp e) hN hv₀ hv2
  have hr := (q d).sample J' (by decide : (1:Fin 3) ≠ 0) (by decide) (by decide)
    hR hj' h2' k (hq d) hN hw₁ hw2
  dsimp only [v,w] at hl hr
  rw [hv,Int.cast_natCast,hy] at hl
  rw [hw,Int.cast_natCast,hx] at hr
  unfold Panel.filtered at hl hr
  rw [hc] at hl
  dsimp only [Panel.scaled]
  rw [← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,div_le_iff₀ hC,
    mul_comm _ C]
  rw [norm_sub_rev] at hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hl hr).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hb e d) (Real.exp_pos _).le

end Sharp.Rapidity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
