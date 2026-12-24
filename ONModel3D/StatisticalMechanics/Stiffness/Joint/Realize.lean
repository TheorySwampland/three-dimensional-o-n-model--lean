module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticePositive
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeCluster
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeWard
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeSpin
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.CurrentMoment
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse

/-! Every ultrafilter of large scales realizes the axioms of the joint moments on the
algebra of families with bounded moments. The means of powers and of products of two
fields are read from the lattice along the ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem hasCurrentMoments (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) :
    HasCurrentMoments β ν T := exists_currentField_seminorm hβ hν hT

variable (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (y : SpinSpace N)
  (U : Ultrafilter Scale) (hU : (U : Filter Scale) ≤ atTop)

theorem mean_current_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ u : Fin 3 → RealTest, Compact u →
    mean U hU (fieldMap hβ hν (hasCurrentMoments hβ hν hT) y (cur u) ^ (2*n)) ≤
      C * dot u u ^ n := by
  obtain ⟨C,hC,H⟩ := exists_currentField_moment_bound hβ hν hT n
  refine ⟨C, hC, fun u _ => ?_⟩
  have hc : Continuous fun K : ℝ => C * K^n := by fun_prop
  refine ge_of_tendsto ((hc.tendsto (dot u u)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (dot u u)))) ?_
  filter_upwards [self_mem_nhdsWithin] with K hK
  refine le_of_tendsto (tendsto_mean U hU _) (hU ((H u K hK).mono fun r hr => ?_))
  refine (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))).trans hr
  rw [evaluate_pow, fieldMap_apply, jointField_cur]

theorem mean_field_bound (n : ℕ) (a : Option (Fin 3)) : ∃ p : Seminorm ℝ RealTest, Continuous p ∧
    ∀ f, mean U hU (fieldMap hβ hν (hasCurrentMoments hβ hν hT) y (Pi.single a f) ^ (2*n)) ≤
      p f ^ (2*n) := by
  obtain ⟨p,hp,H⟩ := exists_field_moment hβ hν (hasCurrentMoments hβ hν hT) y n a
  exact ⟨p, hp, fun f => le_of_tendsto (tendsto_mean U hU _) (hU (H f))⟩

theorem mean_transverse {ρ : ℝ} (hρ : HasResponse β ν T T ρ) (h u : Fin 3 → RealTest)
    (hh : Compact h) (hu : Compact u) :
    mean U hU (fieldMap hβ hν (hasCurrentMoments hβ hν hT) y (cur (curl h)) *
      fieldMap hβ hν (hasCurrentMoments hβ hν hT) y (cur u)) =
        (Ward.contact β ν T T 0 - ρ) * dot (curl h) u := by
  refine mean_eq U hU (((tendsto_transverse hβ hν hT hρ h u hh hu).mono_left hU).congr fun r =>
    integral_congr_ae (.of_forall fun σ => ?_))
  exact congrArg₂ (· * ·) (jointField_cur _ y r (curl h) σ).symm (jointField_cur _ y r u σ).symm

/-- The limiting moments along an ultrafilter of large scales. -/
def system {ρ : ℝ} (hρ : HasResponse β ν T T ρ) :
    System (tempered ν) (Ward.contact β ν T T 0 - ρ) (Ward.contact β ν T T 0)
      ⟪y, T (magnetization ν)⟫_ℝ :=
  have hr := reflectionPositive_of_maximal hβ hν.stationary hν.gibbs hν.length
  have hJ := hasCurrentMoments hβ hν hT
  { mean := mean U hU
    field := fieldMap hβ hν hJ y
    mean_one := mean_one U hU
    mean_sq_nonneg := mean_sq_nonneg U hU
    current_bound := mean_current_bound hβ hν hT y U hU
    spin_bound := mean_spin_bound hβ hν hJ y U hU
    field_bound := mean_field_bound hβ hν hT y U hU
    stationary := fun x _ s v hv => mean_stationary hβ hν hJ hT y U hU x s v hv
    mirror := fun w _ s v _ => mean_mirror hβ hν hJ hT y hr U hU w s v
    positive := fun w I _ _ a s v hv hp => mean_positive hβ hν hJ hT y hr U hU w I a s v hv hp
    cluster := fun v w hv hw => mean_cluster hβ hν hJ hT y U hU hr v w hv hw
    ward := fun _ hg _ s v hv => mean_ward hβ hν hJ hT y U hU hg s v hv
    transverse := mean_transverse hβ hν hT y U hU hρ
    spin_mean := fun f _ => (mean_spin_gaussian hβ hν hJ y U hU f).1
    spin_gaussian := fun f _ => (mean_spin_gaussian hβ hν hJ y U hU f).2 }

/-- The joint moments of the current and one spin component along any ultrafilter
of large scales form a system with the coefficients of the phase. -/
theorem exists_system {ρ : ℝ} (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hρ : HasResponse β ν T T ρ) (y : SpinSpace N) (U : Ultrafilter Scale)
    (hU : (U : Filter Scale) ≤ atTop) :
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra ℝ 𝒜)
      (S : System 𝒜 (Ward.contact β ν T T 0 - ρ) (Ward.contact β ν T T 0)
        ⟪y, T (magnetization ν)⟫_ℝ),
      (∀ (v : Test) (n : ℕ), Tendsto (fun r => ∫ σ, jointField β T (magnetization ν) y r v σ ^ n
        ∂ν.toMeasure) U (𝓝 (S.mean (S.field v ^ n)))) ∧
      ∀ v w : Test, Tendsto (fun r => ∫ σ, jointField β T (magnetization ν) y r v σ *
        jointField β T (magnetization ν) y r w σ ∂ν.toMeasure) U
          (𝓝 (S.mean (S.field v * S.field w))) := by
  refine ⟨tempered ν, inferInstance, inferInstance, system hβ hν hT y U hU hρ, fun v n => ?_,
    fun v w => ?_⟩
  · exact tendsto_mean U hU (fieldMap hβ hν (hasCurrentMoments hβ hν hT) y v ^ n)
  · exact tendsto_mean U hU (fieldMap hβ hν (hasCurrentMoments hβ hν hT) y v *
      fieldMap hβ hν (hasCurrentMoments hβ hν hT) y w)

/-- The systems along all ultrafilters of large scales. -/
theorem hasSystems {ρ : ℝ} (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hρ : HasResponse β ν T T ρ) (y : SpinSpace N) :
    HasSystems β ν T y (Ward.contact β ν T T 0 - ρ) (Ward.contact β ν T T 0)
      ⟪y, T (magnetization ν)⟫_ℝ := fun U hU => by
  obtain ⟨𝒜,h1,h2,S,hp,hm⟩ := exists_system hβ hν hT hρ y U hU
  exact ⟨𝒜, h1, h2, S, fun v _ n => hp v n, fun v w _ _ => hm v w⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
