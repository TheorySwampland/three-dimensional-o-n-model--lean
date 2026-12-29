module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Probe

/-! Translation at independently prescribed velocities

Each differentiated kernel is compared with its centered difference
before the marked spin is moved. The velocity is constant through this
change of variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Selection Selection.Observation.Estimate
open Ward Ward.Radial Ward.Radial.Velocity
open Critical NonGaussian MeasureTheory Filter Stress Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open Discrete.Common.Stokes (windowBox kernel grid kernel_zero signal_eq)
open Response (mesh mesh_val)

variable {n m : ℕ} {h : ℝ}

private theorem variation_at {ν : Mesh.Grid.Law} (z : Spacing → Spacing) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 1 ≤ (n:ℝ)*h) (l : Fin m → Fin 2) (x : Fin m → Site) (b : Fin m → Point 2) (i : Fin m) :
    (∫ σ, External.variation z (mesh n) h (Detector.point (mesh n) ∘ x) l
      b i σ ∂ν.toMeasure) =
      ∑ j, b i j * ∑ v ∈ region m n h,
        ((z (mesh n)).val^m * slot (moving n h j) n h i v) * spinMoment ν l (x+v) := by
  have he (σ : SpinConfiguration 2) :
      External.variation z (mesh n) h (Detector.point (mesh n) ∘ x) l
        b i σ =
      ∑ j, b i j * ∑ v ∈ region m n h,
        ((z (mesh n)).val^m * slot (moving n h j) n h i v) *
          ∏ k, (σ ((x+v) k)).val (l k) := by
    simp only [External.variation,Function.comp_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc,slot_eq z hn hh hℓ]
  have hi (v : Fin m → Site) : Integrable
      (fun σ : SpinConfiguration 2 => ∏ k, (σ ((x+v) k)).val (l k)) ν.toMeasure :=
    (continuous_spinProduct (N := 2) l (x+v)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [he]
  rw [integral_finsetSum _ fun j _ =>
    (integrable_finsetSum _ fun v _ => (hi v).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,integral_finsetSum _ fun v _ => (hi v).const_mul _]
  simp only [integral_const_mul,spinMoment]

private theorem central_mark {ν : Mesh.Grid.Law} (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    (l : Fin m → Fin 2) (x : Fin m → Site) (b : Fin m → Point 2) (i : Fin m) (j : Fin 3) :
    b i j *
      ∑ v ∈ region m n h, slot (central n h j) n h i v * spinMoment ν l (x+v) =
      ∑ v ∈ grid m n h, weights n h v * (b i j / (2*(mesh n).val) * Ward.jump ν l (x+v) i j) := by
  simp only [slot_central,mul_assoc,sub_mul]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,
    shift_sum hn hh hℓ i j (by norm_num) (fun v => spinMoment ν l (x+v)),
    shift_sum hn hh hℓ i j (by norm_num) (fun v => spinMoment ν l (x+v)),
    ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Ward.jump,← add_assoc]
  ring

private theorem average_expansion {ν : Mesh.Grid.Law} (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    (l : Fin m → Fin 2) (x : Fin m → Site) (b : Fin m → Point 2) :
    average ν l x b n h = ∑ i, ∑ j, b i j *
      ∑ v ∈ region m n h, slot (central n h j) n h i v * spinMoment ν l (x+v) := by
  simp only [central_mark hn hh hℓ,average,work,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem velocity_error {ν : Mesh.Grid.Law} {m n : ℕ} {h δ K E D : ℝ}
    (z : Spacing → Spacing) (l : Fin m → Fin 2) (x : Fin m → Site) (v : Fin m → Point 2)
    (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hx : ∀ i j, |v i j| ≤ δ)
    (hk : ∑ v ∈ windowBox n h, |kernel n h v| ≤ K)
    (he : ∀ j, ∑ v ∈ wide n h, |moving n h j v - central n h j v| ≤ E)
    (hd : ∀ v : Fin m → Site, (∀ i, v i ∈ wide n h) → |spinMoment ν l (x+v)| ≤ D) :
    let y := Detector.point (mesh n) ∘ x
    |(External.Shell.drift ν z n h y v l) -
      (z (mesh n)).val ^ m * average ν l x v n h| ≤
      m * 3 * δ * (z (mesh n)).val ^ m * E * K^(m-1) * D := by
  intro y
  have hz : 0 ≤ (z (mesh n)).val ^ m := pow_nonneg (z (mesh n)).property.le m
  have hb : 0 ≤ E * K^(m-1) * D := by positivity
  let F (f : Site → ℝ) (i : Fin m) := ∑ v ∈ Velocity.region m n h, Velocity.slot f n h i v * spinMoment ν l (x+v)
  have hv : (∑ i, ∫ σ, External.variation z (mesh n) h y l v i σ ∂ν.toMeasure) =
      ∑ i, ∑ j, (z (mesh n)).val ^ m *
        (v i j * F (moving n h j) i) := by
    refine Finset.sum_congr rfl fun i _ => (variation_at z hn hh hℓ l x v i).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F,mul_assoc,← Finset.mul_sum]
    exact mul_left_comm ..
  rw [External.Shell.drift,hv,average_expansion hn hh hℓ]
  simp only [Finset.mul_sum (s := Finset.univ),← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin 3, (z (mesh n)).val ^ m * (δ * (E * K^(m-1) * D)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hx i j)
        (Velocity.slot_error hn hh hℓ hE hD l x hk i j (he j) hd) (abs_nonneg _) hδ) hz
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring

open Discrete.Common
open Thermal.Dose.Transport (magnet magnet_pos)
open Gap.Compact (ApartAt ProductControl)
variable {ν : Mesh.Grid.Law}

open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Discrete.Cover (horizon)
open Discrete.Cover.Increment (velocity_cost strain_cost kernel_cost eventually_grid)
open Discrete.Common.Stokes (predictionRadius)

variable {α κ ξ σ : ℝ}

theorem probe_estimated (hν : IsFreeBoundaryState betaChi ν)
    (hp : Mesh.Parameters α κ) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (hm : 0 < m) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {x : Fin m → Site} {v : Fin m → Point 2} {A : Stokes.Potential} {w : ℝ},
        Probe n r M w u x v A → ∀ l : Fin m → Fin 2,
          let y := Detector.point (mesh n) ∘ x
          |External.Shell.drift ν z n h y v l -
            (z (mesh n)).val^m * average ν l x v n h| ≤ error ξ t ^ p := by
  obtain ⟨A₀,hA,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := eventually_prices hν hξ hξ₁ hσ
  obtain ⟨K,hK,hk⟩ := Stokes.kernel_mass
  obtain ⟨C,hC,he⟩ := moving_cost
  have h₀ : 0 < (m:ℝ)*3*C*K^(m-1)*(A₀*B)^m := by positivity
  filter_upwards [hb,kernel_cost hν hp hξ hξ₁ hσ hδ m h₀ p,
    eventually_grid hp hξ hξ₁ hσ hδ,Stokes.scale hp le_rfl] with t hs ht hg hz
  intro n h u r M z x v A w e l
  have hx := separation (r := Contact.width ξ (2*σ) t) (L := predictionRadius ξ σ t)
    (by unfold predictionRadius; omega) e.apart
  have hx' (i j) : |v i j| ≤ (mesh n).val * M := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (e.speed i)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr hz.positive
  have hh : 0 < h := hz.spacing
  have hℓ := (by norm_num : (1:ℝ) ≤ 4).trans hz.length
  have hM := (mesh n).property
  have hm' := magnet_pos hν (show 0 < predictionRadius ξ σ t from
    lt_of_lt_of_le (by decide : 0 < 2) hs.large)
  have hu := velocity_error (ν := ν) z l x v hz.positive hh hℓ
    (mul_nonneg hM.le (Nat.cast_nonneg _)) hK.le
    (show 0 ≤ C / ((n:ℝ)*h^2) by positivity)
    (show 0 ≤ (A₀*(B*magnet ν (predictionRadius ξ σ t)))^m by positivity)
    hx' (hk n hz.positive h hh hℓ) (he n hz.positive h hh hℓ)
    (wide_moment hs hA hc hx hg.2.1 l)
  exact hu.trans ((probe_price m M n h C K A₀ B _ _ hh).trans_le ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
