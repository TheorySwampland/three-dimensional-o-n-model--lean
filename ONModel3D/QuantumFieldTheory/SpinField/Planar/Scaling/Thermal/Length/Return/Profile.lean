module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Geometry
import NonzeroQFT.EuclideanCutoff

/-! The mass at the observed radius vanishes. Every fixed pair of
physical distances then lies in the initial window in the same
row, with constants independent of the pair of distances. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Decay.Flat (mesh mesh_val mesh_vanishing)
open Reheat (profile observation distance distance_limit distance_top)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite tendsto_latticePoint_translationSite)
open scoped Topology

variable {D c : ℝ} {P : FieldLaw 2}

structure Bounds (g : ℝ → ℝ) : Prop where
  positive : ∀ {r}, 0 < r → 0 < g r
  growth : ∃ η a A : ℝ, 0 < η ∧ 0 < a ∧ 0 < A ∧ ∀ x y : ℝ, 0 < x → x ≤ y →
    a * (y / x) ^ (1 + η) * g y ≤ g x ∧ g x ≤ A * (y / x) ^ (3/2:ℝ) * g y

theorem Origin.bounds (h : Origin D P) (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (hm : Meeting D) (hg : WindowGap D) : Bounds (profile P) := by
  obtain ⟨η,a,A,hη,ha,hA,hlat⟩ := lattice_growth hc hd hm hg
  have h₀ := hc.trans_le (h.profile_one hd)
  obtain ⟨b,u,hu,_,hv,hl⟩ := h
  have hf := mesh_vanishing hu
  have hb (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
      a * (y / x) ^ (1 + η) * profile P y ≤ profile P x ∧
      profile P x ≤ A * (y / x) ^ (3/2:ℝ) * profile P y := by
    have hy := hx.trans_le hxy
    let t (i : ℕ) := (distance (mesh (u i)) y : ℝ) / distance (mesh (u i)) x
    let f (i) := observation (b i) (mesh (u i)) (rowUnit (b i) (mesh (u i)))
    have ht : Tendsto t atTop (𝓝 (y / x)) := by
      refine ((distance_limit hf hy).div (distance_limit hf hx) hx.ne').congr ?_
      exact fun i => mul_div_mul_left _ _ (mesh (u i)).property.ne'
    have hw := hv.const_mul y
    rw [mul_zero] at hw
    have he : ∀ᶠ i in atTop, a * t i ^ (1 + η) * f i y ≤ f i x ∧
        f i x ≤ A * t i ^ (3/2:ℝ) * f i y := by
      filter_upwards [(distance_top hf hx).eventually_ge_atTop 1,
        hw.eventually_le_const hD] with i hn hi
      have hp := inv_pos.mpr (mesh (u i)).property
      have hy' : (distance (mesh (u i)) y : ℝ) * m (b i) ≤ D := by
        refine (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos hy hp).le)
          (m_nonneg (in_band (b i).property))).trans ?_
        rwa [mul_assoc,mesh_val,inv_inv]
      have hle := Nat.floor_mono (mul_le_mul_of_nonneg_right hxy hp.le)
      obtain ⟨h₁,h₂⟩ := hlat (b i) _ _ hn hle hy'
      dsimp only [f,t,observation]
      rw [mul_left_comm (a * _),mul_left_comm (A * _)]
      exact ⟨mul_le_mul_of_nonneg_left h₁ (sq_nonneg _),
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)⟩
    have hpow (B p : ℝ) := ((ht.rpow_const (p := p) (.inl
      (div_pos hy hx).ne')).const_mul B).mul (observation_limit hu hl hy)
    exact ⟨le_of_tendsto_of_tendsto (hpow a _) (observation_limit hu hl hx)
      (he.mono fun _ hi => hi.1), le_of_tendsto_of_tendsto (observation_limit hu hl hx)
        (hpow A _) (he.mono fun _ hi => hi.2)⟩
  refine ⟨fun {x} hx => ?_,η,a,A,hη,ha,hA,hb⟩
  rcases le_total x 1 with h' | h'
  · exact lt_of_lt_of_le (by positivity) (hb x 1 hx h').1
  exact pos_of_mul_pos_right (h₀.trans_le (hb 1 x zero_lt_one h').2) (by positivity)

theorem Origin.radial (h : Origin D P) {X : Point 2} (hX : X ≠ 0) :
    Reheat.kernel P X = profile P (Interaction.radius X) := by
  let r := Interaction.radius X
  have hr : 0 < r := Stress.Geometry.radius_pos hX
  apply h.inWindow.kernel_eq
  change r = Interaction.radius (Pi.single 0 r : Point 2)
  simp [Interaction.radius, Pi.single_apply, Real.sqrt_sq hr.le]

theorem Origin.continuous (h : Origin D P) {X : Point 2} (hX : X ≠ 0) :
    ContinuousAt (Reheat.kernel P) X := by
  obtain ⟨b,u,hu,_,_,hl⟩ := h
  let a i := mesh (u i)
  let x (Y : Point 2) (i : ℕ) := translationSite (a i).val Y
  have hf := mesh_vanishing hu
  have hb : Reheat.BoxBound (fun i => XY.freeState (b i)) a (fun i => rowUnit (b i)) 1 :=
    Eventually.of_forall fun i => ⟨input (b i), by rw [one_mul]; rfl⟩
  have hx (Y : Point 2) : Tendsto (fun i => Stress.position (a i) (x Y i)) atTop (𝓝 Y) :=
    tendsto_latticePoint_translationSite (a := fun i => (a i).val)
      ⟨fun i => (a i).property, hf⟩ Y
  have ht (Y) (hY : Y ≠ 0) := point_limit hu hl hY (hx Y)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb'⟩ := Reheat.uniform_near one_pos hX (half_pos hε)
  have hn := hb' hf hb (hx X)
  filter_upwards [Metric.ball_mem_nhds X hδ,eventually_ne_nhds hX] with Y hY hy
  refine lt_of_le_of_lt (le_of_tendsto ((ht Y hy).dist (ht X hX)) ?_) (half_lt_self hε)
  filter_upwards [hn, ((hx Y).dist tendsto_const_nhds).eventually_le_const
    (show dist Y X < δ from hY)] with i hi ht
  exact (Real.dist_eq _ _).trans_le (hi (x Y i) ht)

theorem Origin.continuous_profile (h : Origin D P) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (profile P) r := by
  have hx : (Pi.single 0 r : Point 2) ≠ 0 := fun he =>
    hr.ne' (by simpa using congrFun he 0)
  have hc : Continuous (fun t : ℝ => (Pi.single 0 t : Point 2)) := by
    apply continuous_pi
    intro j
    by_cases hj : j = 0
    · simp [hj]
      exact continuous_id
    simp [hj, continuous_const]
  exact (h.continuous hx).comp (f := fun t => Pi.single 0 t) hc.continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
