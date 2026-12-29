module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Level.Scale

/-! Scaling by an arbitrary energy preserves the true spatial tail.
A cylinder orthogonal to the physical band decays after rescaling
by any strictly smaller energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Reference Critical MeasureTheory Meet.Reading Meet.Reading.Orbit Stress
open Letter.Packet Letter.Packet.Field
open LocalTest (regular reverse)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

theorem atEnergy_scale (d e : ℝ) :
    atEnergy d v = (width m:ℝ)^(d-e) • atEnergy e v := by
  have hb : 0 < (width m:ℝ) := zero_lt_two.trans v.wide
  unfold atEnergy
  rw [smul_smul,← Real.rpow_add hb,sub_add_cancel]

theorem atEnergy_power_val (d : ℝ) (t : ℕ) (x : regular v.fixed) :
    (((atEnergy d v)^t) x).val = ((width m:ℝ)^d)^t • ((step v.fixed)^t) x.val := by
  rw [atEnergy,smul_pow,LinearMap.smul_apply,Submodule.coe_smul_of_tower,reverse_power_val]

theorem atEnergy_spatialTail (d : ℝ) : SpatialTail (atEnergy d v) := by
  let u := (width m:ℝ)^(d-3)
  have hu : 0 ≤ u := by positivity
  have he : atEnergy d v = u • scaledReverse v.estimates := by
    rw [atEnergy_scale v d 3]
    change u • ((width m:ℝ)^(3:ℝ) • reverse v.estimates) = _
    rw [Real.rpow_ofNat]
    rfl
  obtain ⟨H,r,D,C,hr,hr',hD,hC,h⟩ := scaledReverse_spatialTail v.estimates
  refine ⟨H,r,u*D,C,hr,hr',mul_nonneg hu hD,hC,fun t n x hx j hj => ?_⟩
  rw [he,smul_pow,LinearMap.smul_apply,Submodule.coe_smul_of_tower,map_smul,
    norm_smul_of_nonneg (pow_nonneg hu t),mul_pow]
  exact (mul_le_mul_of_nonneg_left (h t n x hx j hj) (pow_nonneg hu t)).trans_eq (by ring)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : regular v.fixed →ₗ[ℝ] V)

theorem decays_of_band {d α : ℝ} (ha : d < α) (hα : 0 ≤ α)
    (hJ : ∀ {n : ℕ} {f : (↥(box n) → A) → ℝ} {x : regular v.fixed},
      x.val = (Hilbert.tests v.q).expand (box n) f → J x = 0 →
      (v.cylinder f).read v.system ∈ (cut Q Δ α)ᗮ) :
    Decays (atEnergy d v) (LinearMap.ker J) := by
  intro p hp
  obtain ⟨C,hC,h⟩ := Digit.Hole.origin_moment v hα hp
  obtain ⟨a,ha'⟩ := exists_nat_ge α
  let b := (width m:ℝ)
  let E := 32*b^2
  let ρ := b^(d-α)
  have hb : 1 < b := one_lt_two.trans v.wide
  have hb' : 0 < b := zero_lt_one.trans hb
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine ⟨a,C*E^α,ρ,mul_nonneg hC' (Real.rpow_nonneg hE _),
    Real.rpow_pos_of_pos hb' _,Real.rpow_lt_one_of_one_lt_of_neg hb (sub_neg.mpr ha),?_⟩
  intro t n x hx hlocal
  have hs : cubes.box n ⊆ box n := cubes.increase (Nat.le_succ n)
  let f := fun y => (source v.fixed).average (cubes.box n) y x.val
  have hx' : x.val = (Hilbert.tests v.q).expand (box n) (f ∘ Meet.Reading.project hs) := by
    rw [← (Hilbert.tests v.q).expand_refine hs]
    exact hlocal.symm.trans ((source v.fixed).localize_apply _ _)
  have huo := h t n (f ∘ Meet.Reading.project hs) (hJ hx' (LinearMap.mem_ker.mp hx))
  have hn : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [← hx'] at huo
  have ht : 0 ≤ (b^d)^t := pow_nonneg (Real.rpow_nonneg hb'.le _) _
  rw [atEnergy_power_val,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul ..),
    toReal_eLpNorm,lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left huo ht).trans ?_
  have hscale : (b^t)^α = (b^α)^t := by
    rw [← Real.rpow_natCast_mul hb'.le,mul_comm (t:ℝ) α,Real.rpow_mul_natCast hb'.le]
  have he : (b^d)^t * (E*((n:ℝ)+1)/b^t)^α = E^α * ρ^t * ((n:ℝ)+1)^α := by
    rw [Real.div_rpow (mul_nonneg hE (zero_le_one.trans hn)) (pow_nonneg hb'.le _),
      Real.mul_rpow hE (zero_le_one.trans hn),hscale]
    dsimp only [ρ]
    rw [Real.rpow_sub hb',div_pow]
    ring
  change (b^d)^t * (C * ((E*((n:ℝ)+1)/b^t)^α * lpNorm x.val p v.q.toMeasure)) ≤ _
  have hweight : ((n:ℝ)+1)^α ≤ Orbit.weight a n :=
    (Real.rpow_le_rpow_of_exponent_le hn ha').trans_eq (Real.rpow_natCast ((n:ℝ)+1) a)
  calc
    _ = C * ((b^d)^t * (E*((n:ℝ)+1)/b^t)^α) * lpNorm x.val p v.q.toMeasure := by ring
    _ = (C*E^α) * ρ^t * (((n:ℝ)+1)^α * lpNorm x.val p v.q.toMeasure) := by rw [he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hweight lpNorm_nonneg)
      (mul_nonneg (mul_nonneg hC' (Real.rpow_nonneg hE _)) (pow_nonneg (Real.rpow_nonneg hb'.le _) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
