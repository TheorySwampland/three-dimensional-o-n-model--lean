module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Sample

/-! Reflected pairings of tables in a horizontal plane. On the lattice the
plane may move with the spacing, and the pairing converges to the
separated correlation of the two tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT MvPolynomial Critical NonGaussian MeasureTheory Filter Matrix
open Critical.Interaction (Kernel)
open Stress (position Tensor magneticExtension)
open Stress.Fixed (Observable IsBoundedObservable)
open Equator.Rigid (axialUnit normalizedKernel)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

/-- Reflection in the plane where the third coordinate is `s`. -/
def turn (s : ℝ) (x : Point 2) : Point 2 := Function.update x 2 (2*s - x 2)

theorem turn_height (s : ℝ) (x : Point 2) : turn s x 2 = 2*s - x 2 := Function.update_self ..

theorem turn_twice (s : ℝ) (x : Point 2) : turn s (turn s x) = x := by
  funext i
  by_cases h : i = 2
  · subst h
    rw [turn_height,turn_height,sub_sub_cancel]
  · rw [turn,Function.update_of_ne h,turn,Function.update_of_ne h]

theorem turn_injective (s : ℝ) : Function.Injective (turn s) :=
  (show Function.Involutive (turn s) from turn_twice s).injective

def flip : Tensor := Matrix.diagonal ![1,1,-1]

theorem flip_orth : flip.transpose * flip = 1 := by
  rw [flip,diagonal_transpose,diagonal_mul_diagonal,← diagonal_one]
  refine congrArg diagonal (funext fun i => ?_)
  fin_cases i <;> simp

theorem turn_eq (s : ℝ) (x : Point 2) : turn s x = flip *ᵥ x + Pi.single 2 (2*s) := by
  funext i
  rw [Pi.add_apply,flip,mulVec_diagonal]
  fin_cases i <;> simp [turn]
  ring

theorem radius_turn (s : ℝ) (x y : Point 2) : radius (turn s x - turn s y) = radius (x - y) := by
  rw [turn_eq,turn_eq,add_sub_add_right_eq_sub,← mulVec_sub,
    Stress.Geometry.radius_mulVec flip_orth]

namespace Table

variable {K : Kernel 2} {Δ s : ℝ} {U V : Set (Point 2)} {S T : Table}

def reflect (s : ℝ) : Table →ₐ[ℝ] Table := push (turn s) fun _ => 1

theorem reflect_twice (s : ℝ) (T : Table) : reflect s (reflect s T) = T := by
  rw [reflect,push_push]
  refine DFunLike.congr_fun (g := AlgHom.id ℝ Table) (algHom_ext fun w => ?_) T
  rw [push_X,Function.comp_apply,turn_twice,one_mul,C_1,one_mul]
  rfl

theorem clean_reflect (s : ℝ) (hT : T ∈ Clean U) : reflect s T ∈ Clean (turn s '' U) :=
  clean_push _ (turn_injective s).injOn hT

theorem value_reflect (hK : (magneticExtension K).IsConformal fun _ => Δ) (s : ℝ)
    (hT : T ∈ Clean U) : value K (reflect s T) = value K T := by
  have h := value_isometry hK flip flip_orth (Pi.single 2 (2*s)) hT
  rwa [show (fun x => flip *ᵥ x + Pi.single 2 (2*s)) = turn s from
    funext fun x => (turn_eq s x).symm] at h

theorem clean_finite (hT : T ∈ Clean U) :
    ∃ V : Finset (Point 2), (V : Set (Point 2)) ⊆ U ∧ T ∈ Clean (V : Set (Point 2)) := by
  classical
  refine Submodule.span_induction ?_ ⟨∅,by simp,zero_mem _⟩ ?_ ?_ hT
  · rintro _ ⟨s,hs,hi,rfl⟩
    refine ⟨s.image Prod.snd,?_,clean_word (fun v hv => ?_) hi⟩
    · rintro _ hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hs v hv
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)
  · rintro S T _ _ ⟨V,hV,hS⟩ ⟨W,hW,hT⟩
    refine ⟨V ∪ W,by rw [Finset.coe_union]; exact Set.union_subset hV hW,add_mem ?_ ?_⟩
    · exact clean_mono (by rw [Finset.coe_union]; exact Set.subset_union_left) hS
    · exact clean_mono (by rw [Finset.coe_union]; exact Set.subset_union_right) hT
  · rintro a T _ ⟨V,hV,hT⟩
    exact ⟨V,hV,Submodule.smul_mem _ a hT⟩

theorem sample_congr {z : ℝ} {π ϖ : Point 2 → Site} (hT : T ∈ Clean U) (h : Set.EqOn π ϖ U) :
    sample z π T = sample z ϖ T := by
  refine clean_induction (p := fun T => sample z π T = sample z ϖ T) hT (fun s hs _ => ?_)
    (by rw [sample_zero,sample_zero]) (fun _ _ h₁ h₂ => by rw [sample_add,sample_add,h₁,h₂])
    (fun a _ h => by rw [sample_smul,sample_smul,h])
  funext σ
  rw [sample_word,sample_word]
  exact Finset.prod_congr rfl fun v hv => by rw [h (hs v hv)]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing} {ϖ : ℕ → Point 2 → Site}

theorem position_axis (b : Spacing) (k : ℤ) (x : Site) :
    position b (axisReflection 2 k x) = turn (b.val * k / 2) (position b x) := by
  funext i
  by_cases h : i = 2
  · subst h
    rw [turn_height]
    simp only [position,axisReflection,Function.update_self,Int.cast_sub]
    ring
  · simp only [position,axisReflection,turn,Function.update_of_ne h]

/-- The reflected pairing on the lattice. The plane may move with the
spacing as long as it converges. -/
theorem pair_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν F (probeUnit ν F p) (a i)) atTop (𝓝 Q))
    (h₁ : S ∈ Clean U) (h₂ : T ∈ Clean V) (hd : Disjoint U (turn s '' V))
    (hU : Tracks a ϖ U) (hV : Tracks a ϖ V) {k : ℕ → ℤ}
    (hk : Tendsto (fun i => (a i).val * k i) atTop (𝓝 (2*s))) :
    Tendsto (fun i => ∫ σ, sample (axialUnit hν (a i)).val (ϖ i) S σ *
        sample (axialUnit hν (a i)).val (ϖ i) T (σ ∘ axisReflection 2 (k i)) ∂ν.toMeasure) atTop
      (𝓝 (value (normalizedKernel Q) (S * reflect s T))) := by
  classical
  let η (i : ℕ) (x : Point 2) : Site :=
    if x ∈ U then ϖ i x else axisReflection 2 (k i) (ϖ i (turn s x))
  have he : Tracks a η (U ∪ turn s '' V) := by
    intro x hx
    by_cases h : x ∈ U
    · exact (hU x h).congr fun i => by simp only [η,ite_eq_left h]
    obtain ⟨y,hy,rfl⟩ := hx.resolve_left h
    have ht : Tendsto (fun i => turn ((a i).val * k i / 2) (position (a i) (ϖ i y))) atTop
        (𝓝 (turn s y)) := by
      have hc : Continuous fun v : ℝ × Point 2 => turn v.1 v.2 := by
        unfold turn
        exact continuous_snd.update 2
          ((continuous_const.mul continuous_fst).sub ((continuous_apply 2).comp continuous_snd))
      have hk' := hk.div_const 2
      rw [mul_div_cancel_left₀ s two_ne_zero] at hk'
      exact (hc.tendsto (s,y)).comp (hk'.prodMk_nhds (hV y hy))
    refine ht.congr fun i => ?_
    simp only [η,ite_eq_right h,turn_twice]
    exact (position_axis _ _ _).symm
  refine (sample_limit hν hS hp ha hl (clean_mul h₁ (clean_reflect s h₂) hd) he).congr fun i => ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  rw [sample_mul]
  refine congrArg₂ (fun x y : ℝ => x*y) ?_ ?_
  · exact congrFun (sample_congr h₁ fun x hx => by simp only [η,ite_eq_left hx]) σ
  · rw [reflect,sample_push,sample_comp]
    refine congrFun (sample_congr h₂ fun x hx => ?_) σ
    have hn : turn s x ∉ U := fun hh => Set.disjoint_left.mp hd hh ⟨x,hx,rfl⟩
    simp only [η,Function.comp_apply,ite_eq_right hn,turn_twice]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
