module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Movement

/-! The pulse limit is an eigenfunctional for outward doubling on the full exterior subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B : ℝ} {v w : Magnetic Q} {F : Test}

variable {Δ d : ℝ} {hQ : HasProducts Q} {X : Pulse} (hs : Scales Q Δ)

theorem grows (s : Spacing) (hs' : 1 ≤ s.val) (hw : w ∈ space Q (1/4)) :
    action hs s w ∈ space Q (1/4) := by
  have hh := (closed Q (1/4)).preimage (action hs s).continuous
  refine closure_minimal (s := (raw Q (1/4) : Set (Magnetic Q))) ?_ hh hw
  rintro _ ⟨Y,hY,rfl⟩
  change action hs s (probe Q Y) ∈ space Q (1/4)
  rw [action_probe]
  exact mem (enlarge Δ s (by linarith only [hs']) hY)

theorem eigen (he : Estimate (X.chain Δ d) hQ) (hv : Germ 1 v) (hn : ‖v‖=1)
    (hm : Tendsto (fun m => ⟪(X.chain Δ d m).value hQ,v⟫_ℝ) atTop (𝓝 1))
    (hw : w ∈ space Q (1/4)) :
    ⟪v,action hs ⟨2,zero_lt_two⟩ w⟫_ℝ = (1/2:ℝ)^d * ⟪v,w⟫_ℝ := by
  have ht := pair he hv hn hm (grows hs ⟨2,zero_lt_two⟩ one_le_two hw)
  have hl := ((pair he hv hn hm hw).comp (tendsto_add_atTop_nat 1)).const_mul ((1/2:ℝ)^d)
  refine tendsto_nhds_unique ht (hl.congr fun m => ?_)
  conv_rhs => rw [X.next hQ hs d m]
  rw [real_inner_smul_left,LinearIsometry.inner_map_map]
  rfl

theorem adjoint_germ (hi : Invariant Q) (hv : Germ 1 v) :
    (motion hi).toContinuousLinearMap.adjoint v ∈ space Q (1/4) := by
  let L := (motion hi).toContinuousLinearMap.adjoint
  have hh := (closed Q (1/4)).preimage L.continuous
  suffices v ∈ closure (L ⁻¹' (space Q (1/4) : Set (Magnetic Q))) by
    rwa [hh.closure_eq] at this
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨F,hF,h⟩ := hv.approx hδ
  exact ⟨_,adjoint_mem hi le_rfl hF,by rwa [dist_eq_norm]⟩

theorem pulse_front (hi : Invariant Q) (ha : a ≤ 1) (hx : X.supported a) :
    motion hi (X.value hQ) ∈ space Q (1/4) := by
  rw [← SetLike.mem_coe,← (closed Q (1/4)).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨n,hn,_⟩ := X.cut hQ hδ
  have hg : Outside (1/4) (across (X.trim n)) :=
    away ha (X.annular hx n) (i := endSite 1) (by simp [endSite])
  refine ⟨_,mem hg,?_⟩
  rw [← motion_probe hi,dist_eq_norm,← map_sub,LinearIsometry.norm_map]
  exact hn

theorem lateral {Y : ℕ → Pulse} (he : Estimate Y hQ) (hv : Germ 1 v) (hn : ‖v‖ = 1)
    (hm : Tendsto (fun m => ⟪(Y m).value hQ,v⟫_ℝ) atTop (𝓝 1)) (hi : Invariant Q) :
    Tendsto (fun m => ⟪v,motion hi ((Y m).value hQ)⟫_ℝ) atTop (𝓝 ⟪v,motion hi v⟫_ℝ) := by
  have hl := pair he hv hn hm (adjoint_germ hi hv)
  simp only [ContinuousLinearMap.adjoint_inner_right,LinearIsometry.coe_toContinuousLinearMap] at hl
  simpa only [real_inner_comm v] using hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
