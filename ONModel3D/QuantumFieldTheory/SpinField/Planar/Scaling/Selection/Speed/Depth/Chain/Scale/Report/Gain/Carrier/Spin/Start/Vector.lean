module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Reads
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The posterior of the block sum as a letter vector with known hidden
function and private change. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed Meet
open Meet.Reading (Hilbert event measurable_event)
open Recovery.Layer.Band.Tree (one combine child child_subset transition)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos tile)
open UniqueCFT.Report (Law)
open scoped Classical RealInnerProductSpace ProbabilityTheory

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℓ M ρ r : ℕ}

theorem poly_bounded (P : Recovery.Letter.Sensor A 0 ℓ) {V : Finset Site} {f : (Site → A) → ℝ}
    (hf : DependsOn f (V : Set Site)) :
    IsBoundedObservable fun σ => ∫ w, f w ∂(reader P).given σ := by
  obtain ⟨g,hg⟩ := poly hf
  obtain ⟨B,hB⟩ := word_bounded hf
  refine ⟨?_,B,fun σ => ?_⟩
  · simp only [hg]
    exact Finset.measurable_sum _ fun y _ => (Finset.measurable_prod _ fun i _ =>
      P.measurable i.val (y i)).mul_const _
  · refine abs_integral_le_integral_abs.trans ((integral_mono (word_integrable hf _).abs
      (integrable_const B) hB).trans_eq ?_)
    rw [integral_const,probReal_univ,one_smul]

theorem tile_box {n : ℕ} {i : Site} (hi : i ∈ box n) : tile 0 ℓ i ⊆ box (combine n ℓ) := by
  have h := child_subset 0 ℓ n 0 ⟨i,hi⟩
  have h₁ : child n 0 ⟨i,hi⟩ = i := by simp [child]
  have h₂ : tile 0 (combine n ℓ) 0 = box (combine n ℓ) := by
    ext x
    rw [tile,Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,mem_box_norm]
    simp [Stress.Fixed.Construction.Mesh.Root.Block.center]
  rwa [h₁,h₂] at h

theorem patch_box {d : Site} {n : ℕ} (hd : d ∈ box n) : patch r d ⊆ box (n+r) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine mem_box_norm.mpr ((norm_add_le _ _).trans ?_)
  push_cast
  exact add_le_add (mem_box_norm.mp hd) (mem_box_norm.mp hy)

/-- A patch which meets the zone of the origin stays in the block. -/
theorem patch_inside (hr : 2*r ≤ ρ) (hρ : ρ ≤ M) {d : Site}
    (hd : ¬Disjoint (patch r d) (zone M ρ 0)) : patch r d ⊆ box M := by
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,he⟩ := mem_image.mp hx'
  rw [smul_zero,zero_add] at he
  have h₁ := mem_box_norm.mp hy
  have h₂ := mem_box_norm.mp hz
  have hd' : d ∈ box (M-ρ+r) := by
    refine mem_box_norm.mpr ?_
    rw [show d = z-y by rw [he]; abel]
    push_cast
    exact (norm_sub_le _ _).trans (add_le_add h₂ h₁)
  exact (patch_box hd').trans (Cut.box_subset (by omega))

variable {ν : ProbabilityMeasure Ω} {p p' : Letters A} {P : Recovery.Letter.Sensor A 0 ℓ}
    {P' : Recovery.Letter.Sensor A 0 (combine M ℓ)} {κ κ' δ δ' : ℝ}

theorem startValue_support {F : (Site → A) → ℝ} (hF : DependsOn F (box r : Set Site)) :
    DependsOn (startValue (reader P) M F) (box (combine (M+r) ℓ) : Set Site) := fun _ _ h =>
  sum_congr rfl fun d hd => poly_support P (fun _ hi => tile_box (patch_box hd hi))
    (patch_depends hF d) h

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem covariance_poly {T : Site → Word A M → Law A} (hT : Central M ρ T)
    {F : (Site → A) → ℝ} (hF : DependsOn F (box r : Set Site)) (d : Site) (a : A) :
    DependsOn (fun w => F (Reference.shift d w)*(T 0 (block M 0 w)).mass a)
      ((patch r d ∪ zone M ρ 0 : Finset Site) : Set Site) := fun _ _ h => congrArg₂ (·*·)
  (patch_depends hF d fun i hi => h i (Finset.mem_coe.mpr (mem_union_left _ (Finset.mem_coe.mp hi))))
  (zone_depends hT 0 a fun i hi => h i (Finset.mem_coe.mpr (mem_union_right _ (Finset.mem_coe.mp hi))))

theorem startChange_support (hr : 2*r ≤ ρ) (hρ : ρ ≤ M) {T : Site → Word A M → Law A}
    (hT : Central M ρ T) {F : (Site → A) → ℝ} (hF : DependsOn F (box r : Set Site)) (a : A) :
    DependsOn (fun σ => startChange (reader P) T F σ a) (box (combine M ℓ) : Set Site) := by
  intro σ τ h
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : Disjoint (patch r d) (zone M ρ 0)
  · rw [covariance_far _ _ hT hF hd,covariance_far _ _ hT hF hd]
  have h₁ := patch_inside hr hρ hd
  have h₂ : zone M ρ 0 ⊆ box M := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [smul_zero,zero_add]
    exact Cut.box_subset (Nat.sub_le _ _) hz
  have h₃ := poly_support P (R := combine M ℓ) (fun i hi => tile_box (union_subset h₁ h₂ hi))
    (covariance_poly hT hF d a) h
  have h₄ := poly_support P (R := combine M ℓ) (fun i hi => tile_box (h₁ hi)) (patch_depends hF d) h
  have h₅ := poly_support P (R := combine M ℓ) (fun i hi => tile_box (h₂ hi)) (zone_depends hT 0 a) h
  exact congrArg₂ (· - ·) h₃ (congrArg₂ (· * ·) h₄ h₅)

theorem start_bounded {T : Site → Word A M → Law A} (hT : Central M ρ T) {F : (Site → A) → ℝ}
    (hF : DependsOn F (box r : Set Site)) :
    Bounded (startValue (reader P) M F) (startChange (reader P) T F) :=
  ⟨bounded_sum _ fun d _ => poly_bounded P (patch_depends hF d),fun a => bounded_sum _ fun d _ =>
    (poly_bounded P (covariance_poly hT hF d a)).sub ((poly_bounded P (patch_depends hF d)).mul
      (poly_bounded P (zone_depends hT 0 a)))⟩

theorem start_reads (h : Reported ν p P κ δ) (h' : Reported ν p' P' κ' δ') (hr : 2*r ≤ ρ) (hρ : ρ ≤ M)
    {T : Site → Word A M → Law A} (hT : Central M ρ T)
    (hP : ∀ σ i a, (P'.read σ i).mass a = ((one P M T).output.read σ i).mass a)
    {F : (Site → A) → ℝ} (hF : DependsOn F (box r : Set Site)) {G : Hilbert p}
    (hG : ⇑G =ᵐ[p.toMeasure] summedBlock M F) {W : Hilbert p'}
    (hW : Recovery.Layer.Band.Tree.Adjoint T p.toMeasure p'.toMeasure G W) :
    Reads (reader P') ν W (startValue (reader P) M F) (startChange (reader P) T F) := by
  have hb := start_bounded (P := P) hT hF
  have hX : DependsOn (startValue (reader P) M F) (box (3*combine M ℓ+1) : Set Site) :=
    (startValue_support hF).mono (Finset.coe_subset.mpr (Cut.box_subset (by
      unfold combine
      have : (M+r)*width ℓ ≤ (3*M)*width ℓ := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_assoc] at this
      omega)))
  have hsource := vector_reads h' hb (fun σ => by
    unfold startChange
    rw [sum_comm]
    exact sum_eq_zero fun d _ => covariance_zero _ _ hT hF d) hX (startChange_support hr hρ hT hF)
  suffices he : h'.vector (source P' (startValue (reader P) M F) (startChange (reader P) T F)) = W from
    he ▸ hsource
  refine box_ext h'.entries_pos ?_
  filter_upwards [hW] with N hN x
  let a₀ : A := Classical.choice inferInstance
  let v (i : Site) : A := if hi : i ∈ box N then x ⟨i,hi⟩ else a₀
  have hv : (box N).restrict v = x := funext fun i => dite_eq_left i.property
  have hsum : DependsOn (summedBlock M F) (box (M+r) : Set Site) := fun w w' e =>
    sum_congr rfl fun d hd => patch_depends hF d fun i hi => e i (patch_box hd hi)
  have h₁ : ⟪(Hilbert.tests p').word (box N) x,W⟫ = ∫ z in event (box N) x, W z ∂p'.toMeasure :=
    L2.inner_indicatorConstLp_one (measurable_event _ _) (measure_ne_top _ _) W
  let I (w : Word A (combine N M)) := (event (box (combine N M)) w).indicator fun _ : Site → A => (1:ℝ)
  have h₂ (w : Word A (combine N M)) : ∫ z in {z | Recovery.Layer.Band.window (box (combine N M)) z = w}, G z ∂p.toMeasure =
      ∫ σ, ∫ z, I w z*summedBlock M F z ∂(reader P).given σ ∂ν.toMeasure :=
    (setIntegral_congr_ae (measurable_event _ _) (hG.mono fun _ e _ => e)).trans
      (word_average h hsum _ w)
  have hf (w : Word A (combine N M)) : DependsOn (fun z => I w z*summedBlock M F z)
      ((box (combine N M) ∪ box (M+r) : Finset Site) : Set Site) := fun z z' e => congrArg₂ (·*·)
    (event_depends _ w fun i hi => e i (Finset.mem_coe.mpr (mem_union_left _ (Finset.mem_coe.mp hi))))
    (hsum fun i hi => e i (Finset.mem_coe.mpr (mem_union_right _ (Finset.mem_coe.mp hi))))
  rw [hsource (box N) x,h₁]
  refine Eq.trans ?_ (hN x).symm
  let J (w : Word A (combine N M)) (σ : Ω) := ∫ z, I w z*summedBlock M F z ∂(reader P).given σ
  have h₄ (w : Word A (combine N M)) : (∫ z in {z | Recovery.Layer.Band.window (box (combine N M)) z = w},
      G z ∂p.toMeasure)*(transition T w).mass x = ∫ σ, J w σ*(transition T w).mass x ∂ν.toMeasure := by
    rw [h₂ w]
    exact (integral_mul_const _ _).symm
  rw [sum_congr rfl fun w _ => h₄ w,← integral_finsetSum _ fun w _ =>
    ((poly_bounded P (hf w)).integrable ν).mul_const _]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hσ := start_score P P' σ (by omega) hρ hT (hP σ) hF
    (S := box N) (Construction.WallGate.origin_mem N) x v hv
  refine hσ.symm.trans ?_
  change _ = ∑ w : Word A (combine N M), (∫ z, I w z*summedBlock M F z ∂(reader P).given σ)*
    (transition T w).mass x
  simp only [← integral_mul_const]
  rw [← integral_finsetSum _ fun w _ => (word_integrable (hf w) _).mul_const _]
  refine integral_congr_ae (.of_forall fun z => ?_)
  let w₀ : Word A (combine N M) := (box (combine N M)).restrict z
  change summedBlock M F z*∏ i ∈ box N, (T i (block M i z)).mass (v i) =
    ∑ w : Word A (combine N M), I w z*summedBlock M F z*(transition T w).mass x
  rw [sum_eq_single_of_mem w₀ (mem_univ _) fun w _ hw => by
    rw [show I w z = 0 from Set.indicator_of_notMem (fun he : (box (combine N M)).restrict z = w =>
      hw he.symm) _,zero_mul,zero_mul]]
  rw [show I w₀ z = 1 from Set.indicator_of_mem (s := event (box (combine N M)) w₀) rfl _,one_mul]
  refine congrArg (summedBlock M F z*·) ?_
  rw [← prod_coe_sort (box N)]
  refine prod_congr rfl fun i _ => ?_
  rw [show v i.val = x i from congrFun hv i]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
