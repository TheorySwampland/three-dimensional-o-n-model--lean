module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Orbit

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction

/-! The lattice multiplier is calibrated once, by the unit axial reading of the selected law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter NonGaussian QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (reading unitReading change Priced)
open Reheat (profile)
open Collision.Ring (Gauge)
open Collision.Fusion (near far near_concentrates far_concentrates)
open scoped Topology

variable {D c : ℝ} {P : FieldLaw 2} {S : LatticeFamily}
    {ν : Path} {z : UnitFn} {μ : FieldLaw 2} {U : Tail} {Γ : Gauge}

theorem Snapshot.point (h : Snapshot ν S z μ U) {x y : Point 2} (hxy : x ≠ y)
    {ι : Type} {L : Filter ι} {v : ι → ℕ} (hv : Tendsto v L (U.val : Filter ℕ))
    {i j : ι → Site} (hi : Tendsto (fun a => Harmonic.Spatial.point (v a) (i a)) L (𝓝 x))
    (hj : Tendsto (fun a => Harmonic.Spatial.point (v a) (j a)) L (𝓝 y)) :
    Tendsto (fun a => Ring.link (ν (v a)) z (v a) (i a) (j a)) L (𝓝 (reading μ 1 x y)) := by
  let X (_ : Fin 1) := x
  let Y (_ : Fin 1) := y
  have hinj : Function.Injective (Sum.elim X Y) := by
    rw [Sum.elim_injective]
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ _ _ => Subsingleton.elim ..,
      fun _ _ => hxy⟩
  have he : kernel U ν z X Y = reading μ 1 x y := by
    obtain ⟨f,hf⟩ := Split.exists_concentrates x
    obtain ⟨g,hg⟩ := Split.exists_concentrates y
    have ht := tendsto_moment_of_concentrates_on h hinj
      (f := fun _ => f) (g := fun _ => g) (fun _ => hf) (fun _ => hg)
    exact Complex.ofReal_injective (tendsto_nhds_unique ht
      (h.mixed_reading 1 hxy (fun _ => f) (fun _ => g) (fun _ => hf) (fun _ => hg)))
  let u (a : ι) := Sum.elim (fun _ : Fin 1 => i a) (fun _ : Fin 1 => j a)
  have hu : Harmonic.Spatial.Lift L v u (Sum.elim X Y) := by
    rintro (_|_)
    · exact hi
    · exact hj
  rw [← he]
  refine (tendsto_read_on h hinj hv hu).congr fun a => ?_
  simp only [Spot.read, Spot.signs, u, Spot.value_sum, List.ofFn_const, List.replicate_one]
  rw [(h.free (v a)).siteMoment_singleton, Complex.ofReal_re]
  rfl

theorem Snapshot.pair (h : Snapshot ν S z μ U) (hc : Control ν z Γ)
    (hu : (U.val : Filter ℕ) ≤ Γ.net) {x y : Point 2} (hxy : x ≠ y) :
    Γ.kernel x y = reading μ 1 x y := by
  let i n := Harmonic.Spatial.index n x
  let j n := Harmonic.Spatial.index n y
  have hi : Tendsto (fun n => Harmonic.Spatial.point n (i n)) (U.val : Filter ℕ) (𝓝 x) :=
    Harmonic.Spatial.grid_limit (tendsto_id.mono_left U.property) tendsto_const_nhds
  have hj : Tendsto (fun n => Harmonic.Spatial.point n (j n)) (U.val : Filter ℕ) (𝓝 y) :=
    Harmonic.Spatial.grid_limit (tendsto_id.mono_left U.property) tendsto_const_nhds
  refine tendsto_nhds_unique ?_ (h.point hxy (v := id) tendsto_id hi hj)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := hc.near hxy hε
  filter_upwards [he.filter_mono hu,Metric.tendsto_nhds.mp hi δ hδ,
    Metric.tendsto_nhds.mp hj δ hδ] with n hn hn' hn''
  rw [Real.dist_eq]
  exact hn _ _ hn'.le hn''.le

theorem Origin.prepare (ho : Origin D P) (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (hm : Meeting D) (hg : WindowGap D) (hS : IsRawField S) :
    ∃ (ν : Path) (z : UnitFn) (U : Tail) (Γ : Gauge),
      SampleAt ν S z (normalized P) Γ U ∧ BoxBound ν z Γ ∧
      Γ.radial = (fun r => (profile P 1)⁻¹ * profile P r) ∧
      (∀ (L : Filter ℝ), (∀ᶠ r in L, 0 < r) → Priced Γ L) ∧ Tendsto Γ.radial atTop (𝓝 0) := by
  have hb := ho.bounds hD hc hd hm hg
  have hp := hb.positive zero_lt_one
  let d : Spacing := ⟨(Real.sqrt (profile P 1))⁻¹,inv_pos.mpr (Real.sqrt_pos.mpr hp)⟩
  obtain ⟨ν,z,U,hr,he,hbox⟩ := ho.realize hD hc hd hb hS d
  let Γ := gauge U d (hb.shape ho)
  have hΓ : Γ.radial = (fun r => (profile P 1)⁻¹ * profile P r) := by
    funext r
    simp only [Γ,gauge,d,inv_pow,Real.sq_sqrt hp.le]
  have hs : Snapshot ν S z (normalized P) U := by
    obtain ⟨M,W,hM⟩ := ho.inWindow.reconstructs
    exact ⟨hr.toSeparatedBound,hr.raw,hr.limit,⟨_,_,reconstructs_smul hM d⟩,
      ho.inWindow.regularLaw_scaled d.property⟩
  have hu : (U.val : Filter ℕ) ≤ Γ.net := le_rfl
  have hp' : unitReading (normalized P) 1 = 1 := by
    have ht : Interaction.radius (0-Pole.tip) = 1 := by
      rw [zero_sub]
      simp [Interaction.radius,Pole.tip_coord]
    change reading (normalized P) 1 0 Pole.tip = _
    rw [← hs.pair he hu Pole.tip_ne_zero.symm]
    change Γ.radial (Interaction.radius (0-Pole.tip)) = _
    rw [ht,hΓ]
    exact inv_mul_cancel₀ hp.ne'
  exact ⟨ν,z,U,Γ,⟨hs,he,hu,fun {_ _} => hs.pair he hu,hp'⟩,hbox,hΓ,
    fun _ => hb.priced d (hb.shape ho),hb.distant_gauge d (hb.shape ho)⟩

theorem Positive.second {ε : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2}
    (h : Positive F ε) (hF : Family s F) (hc : 0 < c) (hd : Density D c)
    (V : Tail) {ν : Path} {S : LatticeFamily} {z : UnitFn} {U : Tail}
    (hs : Snapshot ν S z (normalized (F V)) U) : 0 < unitReading (normalized (F V)) 2 := by
  have hp := hc.trans_le (hF.profile_one hd V)
  let t := (Real.sqrt (profile (F V) 1))⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have he : Fusion.target = Pole.tip := by
    funext i
    by_cases hi : i = 0 <;> simp [Fusion.target,Pole.tip_coord,hi]
  have hu := hs.repeat_reading 2 Pole.tip_ne_zero.symm _ _ near_concentrates
    (he ▸ far_concentrates)
  refine (mul_pos (pow_pos ht 4) h.pos).trans_le (ge_of_tendsto hu ?_)
  filter_upwards [eventually_ge_atTop 10] with j hj
  simp only [normalized,repeated,moment_map_smul,List.length_replicate,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (h.lower V j hj) (pow_pos ht 4).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
