module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Select

/-! Convert moving-point convergence on a fixed separated band into
uniform fading. The test mesh and the insertion mesh can differ by
any ratio in the compact interval prescribed by the band index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

namespace Fade

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {n : ℕ → ℕ} {m : ℕ} {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {σ : Fin 2 → ι} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {i : ι} {y : Config 2 m}

def ZeroAway (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ → ℕ) (F : ℝ → ℕ → Observable) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ β : ℕ → ℕ, Tendsto β atTop atTop →
    ∀ m : ℕ, ∀ l : Fin m → Fin 2, ∀ y : Config 2 m, Function.Injective (withCenter y) →
      (∀ a, 4 * t < ‖y a‖) → ∀ x : ℕ → Fin m → Site,
      Tendsto (fun j => position (mesh (n (β j))) ∘ x j) atTop (𝓝 y) →
      Tendsto (fun j => pairing ν (F t (β j)) (spinWord z (mesh (n (β j))) l (x j)))
        atTop (𝓝 0)

variable {F : ℝ → ℕ → Observable} {d t : ℝ} {J : ℕ}

theorem ZeroAway.band_bound (hF : ZeroAway ν z n F) (ht : 0 < t)
    (ht' : (J : ℝ) * (4 * t) < 1) (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ m ≤ J, ∀ l : Fin m → Fin 2, ∀ x : Fin m → Site,
      position (mesh (n j)) ∘ x ∈ band m J →
      |pairing ν (F t j) (spinWord z (mesh (n j)) l x)| ≤ d := by
  refine (eventually_all_finite (Set.finite_Iic J)).mpr fun m _ =>
    eventually_all.mpr fun l => ?_
  have hh := compact_approximation (n := n) (m := m) (J := J) (d := d)
    (F := fun j x => pairing ν (F t j) (spinWord z (mesh (n j)) l x))
    (f := fun _ => 0) (g := fun _ => 0) (fun _ _ => continuousAt_const)
    (fun _ _ => by simpa using hd) (by
      intro β hβ y hy x hx
      refine hF t ht β hβ m l y (band_distinct hy) ?_ x hx
      intro a
      have ha := hy.2 a.succ 0 a.succ_ne_zero
      simp only [withCenter,Fin.cons_succ,Fin.cons_zero,dist_zero_right] at ha
      exact lt_of_not_ge fun he => ht'.not_ge
        (ha.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg J))))
  simpa only [sub_zero] using hh

theorem ZeroAway.fades (hF : ZeroAway ν z n F)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hn : Tendsto n atTop atTop) :
    Fades ν (magneticTests z) n F := by
  intro L d hd
  obtain ⟨C,hC,hc⟩ := bounded_unit_ratio hν hS h (Nat.succ_pos L)
  let J := (L + 1) * L
  have hcp := pow_pos (zero_lt_one.trans_le hC) L
  have hL : L ≤ J := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
  have ht : Tendsto (fun t : ℝ => (J:ℝ) * (4 * t)) (𝓝[>] 0) (𝓝 0) := by
    have ht₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using (ht₀.const_mul 4).const_mul (J:ℝ)
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const zero_lt_one] with t hp hu
  filter_upwards [hn.eventually hc, hn.eventually_gt_atTop 0,
    hF.band_bound hp hu (div_pos hd hcp)] with j hcj hn' hw
  intro b hb k hk hk' F' hF'
  obtain ⟨m,hm,l,x,hx,rfl⟩ := hF'
  have hk₁ := hk.trans (Nat.mul_le_mul_right _ (Nat.le_succ L))
  have hk₂ := hk'.trans (Nat.mul_le_mul_right _ (Nat.le_succ L))
  have hy := band_change hn' (Nat.succ_pos L) hk₁ hk₂ hx
  have hbd := hw m ((hm.trans hb).trans hL) l x (band_mono (Nat.mul_le_mul_left _ hb) hy)
  rw [pairing_change ν z (mesh (n j)),abs_mul,abs_of_pos
    (pow_pos (div_pos (z _).property (z _).property) _)]
  have hm' : ((z (mesh k)).val / (z (mesh (n j))).val) ^ m ≤ C ^ L :=
    (pow_le_pow_left₀ (div_nonneg (z _).property.le (z _).property.le) (hcj k hk₁ hk₂) _).trans
      (pow_le_pow_right₀ hC (hm.trans hb))
  exact (mul_le_mul hm' hbd (abs_nonneg _) hcp.le).trans_eq (mul_div_cancel₀ _ hcp.ne')

end Fade

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
