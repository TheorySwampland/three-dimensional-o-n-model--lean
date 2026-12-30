module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Center
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The table at rest is a limit of its images under motions with a remote
pole. Its reflected norms and its price therefore decay like the price of
the images. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric Matrix
open Stress (magneticExtension Tensor)
open Stress.Insertion.Radial (UnitRadius)
open Stress.Geometry (radius_sq)
open Equator.Rigid (normalizedKernel)
open Mobius Mobius.Table
open scoped Topology

/-- The reflection of the first coordinate. -/
def mirror : Tensor := Matrix.diagonal ![-1,1,1]

theorem mirror_apply (x : Point 2) : mirror *ᵥ x = x - (2 * x 0) • Pi.single 0 1 := by
  funext j
  rw [mirror,Matrix.mulVec_diagonal]
  fin_cases j <;> simp; ring

/-- A motion close to the identity with the pole at distance `a`. -/
def remote (a : ℝ) (ha : 0 < a) : Motion where
  base := -(a • Pi.single 0 1)
  pole := a • Pi.single 0 1
  scale := a^2
  pos := by positivity
  frame := mirror
  orth := by
    rw [mirror,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext j
    fin_cases j <;> simp

/-- The conformal factor of the motion with inverse distance `u`. -/
def slope (u : ℝ) (x : Point 2) : ℝ := 1 - 2*u*x 0 + u^2 * (x ⬝ᵥ x)

private theorem offset_sq {a : ℝ} (ha : 0 < a) (x : Point 2) :
    radius (x - a • Pi.single 0 1)^2 = a^2 * slope a⁻¹ x := by
  have h : (Pi.single 0 1 : Point 2) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have h₁ : x ⬝ᵥ (Pi.single 0 1 : Point 2) = x 0 := by simp
  have h₂ : (Pi.single 0 1 : Point 2) ⬝ᵥ x = x 0 := by simp
  rw [radius_sq]
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,h,h₁,h₂,smul_eq_mul,slope]
  field_simp
  ring

theorem remote_weight {a : ℝ} (ha : 0 < a) (x : Point 2) :
    (remote a ha).weight x = (slope a⁻¹ x)⁻¹ := by
  change a^2 / radius (x - a • Pi.single 0 1)^2 = _
  rw [offset_sq ha,← div_div,div_self (by positivity),one_div]

theorem remote_map {a : ℝ} (ha : 0 < a) {x : Point 2} (hx : slope a⁻¹ x ≠ 0) :
    (remote a ha).map x = (slope a⁻¹ x)⁻¹ • (x - (2 * x 0) • Pi.single 0 1) +
      ((2 * x 0 - a⁻¹ * (x ⬝ᵥ x)) / slope a⁻¹ x) • Pi.single 0 1 := by
  change -(a • Pi.single 0 1) + a^2 • mirror *ᵥ inversion (x - a • Pi.single 0 1) = _
  rw [inversion,offset_sq ha,mirror_apply]
  funext j
  have hs : slope a⁻¹ x = 1 - 2*a⁻¹*x 0 + a⁻¹^2 * (x ⬝ᵥ x) := rfl
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have h₀ : (Pi.single 0 1 : Point 2) 0 = 1 := by simp
  rw [h₀]
  generalize slope a⁻¹ x = D at hs hx ⊢
  have hd : x ⬝ᵥ x = a^2*(D-1) + 2*a*x 0 := by
    rw [hs]
    field_simp
    ring
  rw [hd]
  field_simp
  ring

private theorem slope_limit {I : Type*} {l : Filter I} {u : I → ℝ} {x : I → Point 2} {x₀ : Point 2}
    (hu : Tendsto u l (𝓝 0)) (hx : Tendsto x l (𝓝 x₀)) : Tendsto (fun i => slope (u i) (x i)) l (𝓝 1) := by
  have hc : Continuous fun q : ℝ × Point 2 => slope q.1 q.2 := by
    unfold slope dotProduct
    fun_prop
  have h := (hc.tendsto (0,x₀)).comp (hu.prodMk_nhds hx)
  rw [show slope 0 x₀ = 1 by simp [slope]] at h
  exact h

theorem remote_limit {x : ℕ → Point 2} {x₀ : Point 2} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun i : ℕ => (remote ((i:ℝ)+1) (by positivity)).map (x i)) atTop (𝓝 x₀) ∧
      Tendsto (fun i : ℕ => (remote ((i:ℝ)+1) (by positivity)).weight (x i)) atTop (𝓝 1) := by
  have hu : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hs := slope_limit hu hx
  have hi := hs.inv₀ one_ne_zero
  rw [inv_one] at hi
  have hx₀ : Tendsto (fun i => x i 0) atTop (𝓝 (x₀ 0)) := ((continuous_apply 0).tendsto x₀).comp hx
  have hd : Tendsto (fun i => x i ⬝ᵥ x i) atTop (𝓝 (x₀ ⬝ᵥ x₀)) := by
    have hc : Continuous fun q : Point 2 => q ⬝ᵥ q := by unfold dotProduct; fun_prop
    exact (hc.tendsto x₀).comp hx
  refine ⟨?_,hi.congr fun i => (remote_weight _ _).symm⟩
  have h₁ := (hi.smul (hx.sub ((hx₀.const_mul 2).smul_const (Pi.single 0 1 : Point 2)))).add
    ((((hx₀.const_mul 2).sub (hu.mul hd)).div hs one_ne_zero).smul_const (Pi.single 0 1 : Point 2))
  have h₂ : (1:ℝ) • (x₀ - (2 * x₀ 0) • (Pi.single 0 1 : Point 2)) +
      ((2 * x₀ 0 - 0 * (x₀ ⬝ᵥ x₀)) / 1) • (Pi.single 0 1 : Point 2) = x₀ := by
    rw [one_smul,zero_mul,sub_zero,div_one,sub_add_cancel]
  rw [h₂] at h₁
  refine h₁.congr' ?_
  filter_upwards [hs.eventually_ne one_ne_zero] with i hi
  exact (remote_map _ hi).symm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : ℝ}

/-- The reflected norm of a table at rest from the price of its images. -/
theorem rest_bound (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → Letter.Packet.Field.Radial.System Q Δ →
      ∀ {Z : Table} {M r : ℝ}, 0 < r → Z ∈ Clean (Ball 0 r) → Moved hν F p Q Δ Z 0 r M →
        ∀ s, 16*r < s → value (normalizedKernel Q) (Z * reflect s Z) ≤ (C*M)^2 := by
  obtain ⟨C,hC,hc⟩ := controlled hν
  refine ⟨C,hC,?_⟩
  intro F p Q Δ hS hp hQ sys Z M r hr hZ hmov s hs
  let h (i : ℕ) : Motion := remote ((i:ℝ)+1) (by positivity)
  have hzero (i : ℕ) : (h i).map 0 = 0 ∧ (h i).weight 0 = 1 := by
    have h₁ : slope ((i:ℝ)+1)⁻¹ 0 = 1 := by simp [slope]
    refine ⟨?_,by rw [remote_weight,h₁,inv_one]⟩
    rw [remote_map _ (by rw [h₁]; exact one_ne_zero)]
    simp
  have hconv : Converges atTop (fun i => act Δ (h i) Z) Z (Ball 0 r) := by
    have h₁ := (Converges.const (l := atTop) hZ).push (f := fun i => (h i).map) (f₀ := id)
      (u := fun i x => (h i).weight x^Δ) (u₀ := fun _ => 1) (fun x₀ _ x hx =>
        ⟨(remote_limit hx).1,by
          have := (remote_limit hx).2.rpow_const (p := Δ) (Or.inl one_ne_zero)
          rwa [Real.one_rpow] at this⟩) (Set.injOn_id _)
    rw [push_id hZ (fun _ _ => rfl) fun _ _ => rfl,Set.image_id] at h₁
    exact h₁
  have hd : Disjoint (Ball (0 : Point 2) r) (turn s '' Ball 0 r) := by
    refine Set.disjoint_left.mpr ?_
    rintro x (hx : radius (x - 0) < r) ⟨y,(hy : radius (y - 0) < r),rfl⟩
    rw [sub_zero] at hx hy
    have := (turn_length y (by linarith only [hs,hr] : 0 ≤ s)).1
    linarith only [this,hx,hy,hs,hr]
  have hsym := symmetric sys.geometry.conformal
  have hlim := (hconv.mul (hconv.reflect s) hd).value (K := fun _ => normalizedKernel Q)
    (fun n i x x₀ hx ht => (sys.geometry.continuous n i x₀ hx).tendsto.comp ht) (fun _ => hsym) hsym
  refine le_of_tendsto hlim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1024*r)] with i hi
  have hfar : Far (h i) 0 r 1024 := by
    refine ⟨hr,by norm_num,?_⟩
    change 1024*r ≤ radius ((((i:ℝ)+1) • Pi.single 0 1 : Point 2) - 0)
    have h₁ : radius (Pi.single 0 1 : Point 2) = 1 := by simp [radius,Pi.single_apply]
    rw [sub_zero,Stress.Geometry.radius_smul (by positivity),h₁,mul_one]
    linarith only [hi]
  have hin := act_inside (h i) (Δ := Δ) hZ (hfar.relax hr le_rfl (by linarith only [hr])) (hzero i).1
  have hprice := hmov (h i) (hzero i).1 hfar
  rw [(hzero i).2,one_mul] at hin hprice
  exact (hc hS hp hQ (mul_pos two_pos hr) hin hprice).2 s (by linarith only [hs])

/-- The price of a table at rest decays with the power of its vector. -/
theorem rest_power (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ b) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → Letter.Packet.Field.Radial.System Q Δ →
      ∀ {Z : Table} {M N t₀ : ℝ}, 0 ≤ M → 0 ≤ N → 0 ≤ t₀ → Z ∈ Clean (Inner 0 unit) →
        Moved hν F p Q Δ Z 0 unit M → Priced hν F p Q Z 1 M → Falls Q Δ b t₀ N Z →
          ∀ R : ℝ, 2 < R → 32*R*t₀ ≤ 1 → Priced hν F p Q Z R (C*(M+N)/R^b) := by
  obtain ⟨C₁,hC₁,h₁⟩ := moved_power hν hb
  obtain ⟨C₂,hC₂,h₂⟩ := rest_bound hν
  obtain ⟨C₃,hC₃,h₃⟩ := transfer hν hb
  refine ⟨C₃*(1+C₂*C₁),by positivity,?_⟩
  intro F p Q Δ hS hp hQ s Z M N t₀ hM hN ht₀ hZ hmov hprice hdec R hR hRt
  have hin : Z ∈ Clean (ball 0 1) := by
    refine clean_mono (fun x hx => ?_) hZ
    have hx' : radius (x - 0) < unit := hx.2
    rw [mem_ball,dist_eq_norm]
    have h₄ := Current.Multiple.norm_le_radius (x - 0)
    unfold unit at hx'
    linarith only [hx',h₄]
  have hR₀ : 0 < R := by linarith only [hR]
  refine (h₃ hS hp hQ (A := C₂*C₁*(M+N)) one_pos (by linarith only [hR]) (by positivity) hin hprice
    fun σ hσ => ?_).mono ?_
  · have hσ₀ : 0 < σ := by linarith only [hσ.1]
    have h₄ := h₁ hS hp hQ s hM hN hZ hmov hdec (32*σ) (by linarith only [hσ.1])
      ((mul_le_mul_of_nonneg_right (by linarith only [hσ.2]) ht₀).trans hRt)
    have h₅ := h₂ hS hp hQ s (by have := unit_pos; positivity) (clean_mono (inner_wide
      (le_mul_of_one_le_left unit_pos.le (by linarith only [hσ.1]))) hZ) h₄ σ (by
        unfold unit
        linarith only [hσ₀])
    have hpow : 0 < σ^b := Real.rpow_pos_of_pos hσ₀ b
    have hpow' : σ^b ≤ (32*σ)^b := Real.rpow_le_rpow hσ₀.le (by linarith only [hσ₀]) hb
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₅) hpow.le).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    calc
      _ = C₂*C₁*(M+N) * (σ^b/(32*σ)^b) := by ring
      _ ≤ C₂*C₁*(M+N) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (hpow.trans_le hpow')).mpr hpow') (by positivity)
      _ = _ := mul_one _
  · rw [Real.one_rpow,one_mul]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hR₀.le _)
    rw [mul_assoc C₃]
    refine mul_le_mul_of_nonneg_left ?_ hC₃.le
    linarith only [hN]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
