module

public import ONModel3D.StatisticalMechanics.Stiffness.Assembly.Stabilizer
public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Direction

/-! The stiffness law from its two inputs: the upper bound of every tilted
plane in the ordered phases and the zero response at zero magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram Assembly
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- The two inputs of the assembly at every positive inverse temperature. -/
structure HasInputs (N : ℕ+) : Prop where
  plane : ∀ β : ℝ, 0 < β → 0 < spontaneousMagnetization N β →
    ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsPhase β ν → ∀ e : Spin N,
      magnetization ν = spontaneousMagnetization N β • e.val → HasPlaneBound β ν e
  zero : ∀ β : ℝ, 0 < β → spontaneousMagnetization N β = 0 →
    ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsPhase β ν →
      ∀ T S : SpinSpace N →L[ℝ] SpinSpace N, T.adjoint = -T → S.adjoint = -S →
        HasResponse β ν T S 0

namespace Assembly

/-- The coefficients of one phase whose mean is on a coordinate axis. -/
theorem exists_coefficients (hN : 2 ≤ N.val) (h : HasInputs N) {a q : Fin N} (hq : q ≠ a)
    {β : ℝ} (hβ : 0 < β) : ∃ r A : ℝ, 0 ≤ r ∧
      HasResponse β (ExternalField.zeroState β (pole a)) (basicRotation a q)
        (basicRotation a q) r ∧
      (spontaneousMagnetization N β = 0 → r = 0) ∧
      (0 < spontaneousMagnetization N β → 0 < A ∧
        HasSpinAmplitude (ExternalField.zeroState β (pole a)) (pole a) A ∧
        r * A = spontaneousMagnetization N β ^ 2) := by
  have hν := (Continuity.isPhaseFamily_zeroState (pole a)).isPhase hβ
  have hm := (ExternalField.zeroState_spec hβ (pole a)).2.2
  rcases (spontaneousMagnetization_mem_Icc N β).1.eq_or_lt with hz | hz
  · exact ⟨0,0,le_rfl,h.zero β hβ hz.symm _ hν _ _ (basicRotation_skew _ _)
      (basicRotation_skew _ _),fun _ => rfl,fun h' => absurd hz h'.ne⟩
  · obtain ⟨r,hr0,hr⟩ := exists_response hN hβ hν (hasTwistSymbols hN hβ hν) _
      (basicRotation_skew a q)
    obtain ⟨A,hA,-,-,hs⟩ := hasSpinAmplitude hN hβ hν (hasSpinSymbols hβ hν) (pole a) hz hm
    exact ⟨r,A,hr0,hr,fun h' => absurd h' hz.ne',fun _ => ⟨hA,hs,
      product_of_bound hβ hν hq hm (h.plane β hβ hz _ hν _ hm) hr hs hA hN⟩⟩

theorem response_phase (hN : 2 ≤ N.val) (h : HasInputs N) {a q : Fin N} (hq : q ≠ a)
    {β r A : ℝ} (hβ : 0 < β)
    (hr : HasResponse β (ExternalField.zeroState β (pole a)) (basicRotation a q)
      (basicRotation a q) r)
    (hz : spontaneousMagnetization N β = 0 → r = 0)
    (hA : 0 < spontaneousMagnetization N β → 0 < A ∧
      HasSpinAmplitude (ExternalField.zeroState β (pole a)) (pole a) A ∧
      r * A = spontaneousMagnetization N β ^ 2)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hν : IsPhase β ν) {e : Spin N}
    (hm : magnetization ν = spontaneousMagnetization N β • e.val)
    {T S : SpinSpace N →L[ℝ] SpinSpace N} (hT : T.adjoint = -T) (hS : S.adjoint = -S) :
    HasResponse β ν T S (r * ⟪T e.val,S e.val⟫_ℝ) := by
  rcases (spontaneousMagnetization_mem_Icc N β).1.eq_or_lt with h0 | h0
  · rw [hz h0.symm,zero_mul]
    exact h.zero β hβ h0.symm ν hν T S hT hS
  have hu (μ : ProbabilityMeasure (SpinConfiguration N)) (hμ : IsPhase β μ)
      (hmu : magnetization μ = spontaneousMagnetization N β • EuclideanSpace.single a 1) :
      μ = ExternalField.zeroState β (pole a) :=
    (ExternalField.zeroState_iff hβ (pole a) μ).mp ⟨hμ.stationary,hμ.gibbs,hmu⟩
  refine response_every_direction (m := spontaneousMagnetization N β) hβ a
    (fun μ hμ hmu p hp => ?_) (fun μ hμ hmu p p' hp hp' hpp => ?_) hν hm hT hS
  · obtain rfl := hu μ hμ hmu
    exact Generator.response_transverse hq (fun U hU => hμ.rotate_eq hβ hmu U hU) hr p hp
  · obtain rfl := hu μ hμ hmu
    exact stabilizer_of_bound hβ hμ hp hp' hpp hmu (h.plane β hβ h0 _ hμ (pole a) hmu)
      (hA h0).2.1 (hA h0).1 hN

theorem amplitude_phase {a : Fin N} {β A : ℝ} (hβ : 0 < β)
    (hA : HasSpinAmplitude (ExternalField.zeroState β (pole a)) (pole a) A)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hν : IsPhase β ν) {e : Spin N}
    (hm : magnetization ν = spontaneousMagnetization N β • e.val) : HasSpinAmplitude ν e A := by
  obtain ⟨U,hU⟩ := Generator.exists_rotate_axis e a
  have hs : rotatePoint U e = pole a := Subtype.ext hU
  have hu := hν.rotate U
  have he : rotateLaw U ν = ExternalField.zeroState β (pole a) :=
    (ExternalField.zeroState_iff hβ (pole a) _).mp ⟨hu.stationary,hu.gibbs,by
      rw [magnetization_rotate,hm,map_smul,hU]
      rfl⟩
  exact hasSpinAmplitude_rotate_iff (U := U) |>.mp (by rw [he,hs]; exact hA)

end Assembly

/-- The stiffness law from its two inputs. -/
theorem stiffness_law_of_inputs (hN : 2 ≤ N.val) (h : HasInputs N) :
    ∃ ρ A : ℝ → ℝ, ContinuousOn ρ (Set.Ioi 0) ∧
      ContinuousOn A {β | 0 < β ∧ 0 < spontaneousMagnetization N β} ∧
      ∀ β, 0 < β → ResponseLaw N β (ρ β) (A β) := by
  classical
  let a : Fin N := ⟨0,by omega⟩
  let q : Fin N := ⟨1,by omega⟩
  have hq : q ≠ a := by simp [a,q,Fin.ext_iff]
  choose r A h0 hr hz hA using fun β : Set.Ioi (0:ℝ) => exists_coefficients hN h hq β.2
  let ρ : ℝ → ℝ := fun β => if hβ : 0 < β then r ⟨β,hβ⟩ else 0
  let B : ℝ → ℝ := fun β => if hβ : 0 < β then A ⟨β,hβ⟩ else 0
  have hρe {β : ℝ} (hβ : 0 < β) : ρ β = r ⟨β,hβ⟩ := dite_eq_left hβ
  have hBe {β : ℝ} (hβ : 0 < β) : B β = A ⟨β,hβ⟩ := dite_eq_left hβ
  have hc := Continuity.continuousOn_coefficients (e := pole a) (i := a) (q := q) rfl
    (Continuity.isPhaseFamily_zeroState (pole a)) (ρ := ρ) (A := B)
    (fun β hβ => hρe hβ ▸ hr ⟨β,hβ⟩)
    (fun β hβ hm => hBe hβ ▸ ⟨(hA ⟨β,hβ⟩ hm).1,(hA ⟨β,hβ⟩ hm).2.1⟩)
    (fun β hβ hm => by rw [hρe hβ,hBe hβ]; exact (hA ⟨β,hβ⟩ hm).2.2)
    (fun β hβ hm => (hρe hβ).trans (hz ⟨β,hβ⟩ hm))
  refine ⟨ρ,B,hc.1,hc.2,fun β hβ => ?_⟩
  rw [hρe hβ,hBe hβ]
  have hm0 := (spontaneousMagnetization_mem_Icc N β).1
  have hon : 0 < r ⟨β,hβ⟩ ↔ 0 < spontaneousMagnetization N β := by
    refine ⟨fun hp => hm0.lt_of_ne fun he => hp.ne' (hz ⟨β,hβ⟩ he.symm),fun hp => ?_⟩
    obtain ⟨hA0,-,he⟩ := hA ⟨β,hβ⟩ hp
    exact pos_of_mul_pos_left (he ▸ pow_pos hp 2) hA0.le
  have hdir (ν : ProbabilityMeasure (SpinConfiguration N)) (hν : IsPhase β ν) : ∃ e : Spin N,
      magnetization ν = spontaneousMagnetization N β • e.val := by
    rcases hm0.eq_or_lt with hm | hm
    · refine ⟨pole a,?_⟩
      rw [← hm,zero_smul,← norm_eq_zero,hν.length,← hm]
    · refine ⟨⟨(spontaneousMagnetization N β)⁻¹ • magnetization ν,?_⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_smul,hν.length,Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hm.ne']
      · exact (smul_inv_smul₀ hm.ne' _).symm
  have hresp (ν : ProbabilityMeasure (SpinConfiguration N)) (hν : IsPhase β ν) (e : Spin N)
      (hm : magnetization ν = spontaneousMagnetization N β • e.val)
      (T S : SpinSpace N →L[ℝ] SpinSpace N) (hT : T.adjoint = -T) (hS : S.adjoint = -S) :=
    response_phase hN h hq hβ (hr ⟨β,hβ⟩) (hz ⟨β,hβ⟩) (hA ⟨β,hβ⟩) hν hm hT hS
  refine ⟨h0 _,hon,fun hm => ⟨(hA ⟨β,hβ⟩ hm).1,(hA ⟨β,hβ⟩ hm).2.2⟩,fun e => ?_,
    fun ν hν => ?_,planar_response_of_phase hβ hon fun μ hμ => ?_⟩
  · have hs := ExternalField.zeroState_spec hβ e
    exact ⟨_,Amplitude.ergodic_of_phase hβ
      ((Continuity.isPhaseFamily_zeroState e).isPhase hβ),hs.2.2⟩
  · have hp : IsPhase β ν := ⟨hν.2.1,hν.1,ergodic_length_all hβ hν⟩
    obtain ⟨e,he⟩ := hdir ν hp
    exact ⟨e,he,hresp ν hp e he,fun hm => amplitude_phase hβ (hA ⟨β,hβ⟩ hm).2.1 hp he⟩
  · obtain ⟨e,he⟩ := hdir μ hμ
    exact ⟨e,hresp μ hμ e he⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
