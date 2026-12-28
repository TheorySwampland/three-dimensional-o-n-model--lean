module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Bound

/-! The connected part vanishes as the inner word contracts. The
external dipole is held fixed during this limit, so its expectation
can be divided out at the end. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian Set
open QFTInfra.Foundation (Config Point)
open Reheat (profile)
open scoped Topology

variable {n : ℕ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {T : ℕ → ℝ} {t d C Δ : ℝ} {P Q : FieldLaw 2}
    {X : Config 2 n} {y z c : Point 2} {r : ℕ → ℝ}

theorem remote (X : Config 2 n) (hy : 1 < dist c y) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ i, 1 ≤ dist (inward X c (r j) i) y := by
  refine eventually_all.mpr fun i => ?_
  have hx : Tendsto (fun j => inward X c (r j) i) atTop (𝓝 c) := by
    simpa only [inward,zero_smul,add_zero] using (hr.smul_const (X i - c)).const_add c
  exact (hx.dist tendsto_const_nhds).eventually_const_le hy

theorem vanishing (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hc : PairCost P Δ C) (hΔ : 0 < Δ)
    (hrate : Tendsto (fun i => rate betaChi T m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (l : Fin n → Bool) (hd : d ∈ Ioc (0:ℝ) 1)
    (hsep : ∀ i j, i ≠ j → d ≤ dist (X i) (X j))
    (hy : 1 < dist c y) (hz : 1 < dist c z) (hyz : y ≠ z)
    (hr : ∀ j, r j ∈ Ioc (0:ℝ) 1) (hr₀ : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j => (r j) ^ (Δ*n) * connected P l (inward X c (r j)) y z)
      atTop (𝓝 0) := by
  have hm : Tendsto (fun j => (r j * d) ^ Δ * allowance l C / d ^ (Δ*n)) atTop (𝓝 0) := by
    simpa only [zero_mul,Real.zero_rpow hΔ.ne',zero_div] using
      ((((hr₀.mul_const d).rpow_const (.inr hΔ.le)).mul_const (allowance l C)).div_const (d^(Δ*n)))
  have he : ∀ᶠ j in atTop, 0 ≤ (r j) ^ (Δ*n) * connected P l (inward X c (r j)) y z ∧
      (r j) ^ (Δ*n) * connected P l (inward X c (r j)) y z ≤
        (r j * d) ^ Δ * allowance l C / d ^ (Δ*n) := by
    filter_upwards [remote X hy hr₀,remote X hz hr₀] with j hj hk
    have h₁ : r j * d ∈ Ioc (0:ℝ) 1 :=
      ⟨mul_pos (hr j).1 hd.1,(mul_le_of_le_one_right (hr j).1.le hd.2).trans (hr j).2⟩
    obtain ⟨hpos,hu⟩ := bound hν hS hp h hT ht hC hc hrate hg l h₁
      (fun i k hik => (mul_le_mul_of_nonneg_left (hsep i k hik) (hr j).1.le).trans_eq
        (distance X c (hr j).1.le i k).symm) hj hk hyz
    rw [Real.mul_rpow (hr j).1.le hd.1.le, mul_comm _ (d ^ _),mul_assoc] at hu
    exact ⟨mul_nonneg (Real.rpow_nonneg (hr j).1.le _) hpos,
      (le_div_iff₀' (Real.rpow_pos_of_pos hd.1 _)).mpr hu⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (he.mono fun _ h' => h'.1) (he.mono fun _ h' => h'.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
