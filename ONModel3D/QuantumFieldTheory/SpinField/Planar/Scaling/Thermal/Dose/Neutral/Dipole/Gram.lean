module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Word

/-! Vacuum and trace pairings in the true radial magnetic
space. The four-point calculation uses only separated values
and the original normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)

def emptyWord : Word where
  length := 0
  label := Fin.elim0
  point := Fin.elim0
  distinct := fun i => Fin.elim0 i
  nonzero i := Fin.elim0 i
  inside i := Fin.elim0 i

def vacuum (K : Kernel 2) (Δ : ℝ) : Magnetic K Δ :=
  vector (magneticExtension K) Δ emptyWord

theorem vacuum_weight : emptyWord.scale Δ = 1 := by
  change (∏ i : Fin 0, radius (emptyWord.point i) ^ (2*Δ)) = _
  simp

theorem raw_inner (h : Geometry K Δ) (a b : Word) :
    ⟪vector (magneticExtension K) Δ a,vector (magneticExtension K) Δ b⟫_ℝ =
      (a.scale Δ)⁻¹ * K (a.length+b.length) (Fin.append a.label b.label)
        (Fin.append a.outer b.point) := by
  rw [inner_vector h.conformal,pairing]
  exact congrArg ((a.scale Δ)⁻¹ * ·)
    (congrFun (magneticExtension_spin K _ (Fin.append a.label b.label)) _)

variable (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
include h

theorem vacuum_unit : ⟪vacuum r.K Δ,vacuum r.K Δ⟫_ℝ = 1 := by
  rw [vacuum,raw_inner h,vacuum_weight,inv_one,one_mul]
  let l : Fin 0 → Fin 2 := Fin.append emptyWord.label emptyWord.label
  let x : Config 2 0 := Fin.append emptyWord.outer emptyWord.point
  have hi : Function.Injective x := fun i => Fin.elim0 i
  have he := r.probe_kernel l hi
  rw [pow_zero,div_one] at he
  change r.K 0 l x = _
  rw [← he]
  unfold Equator.Magnetic.kernel
  rw [ite_eq_left hi]
  exact (show Tendsto (fun j => FirstZero.Ball.RealWord Q l (Rotation.probes x j)) atTop
    (𝓝 1) by simp [FirstZero.Ball.RealWord,mixedMoment]).limUnder_eq

theorem vacuum_doublet (ht : 0 < t) (ht' : t < 1) (i : Fin 2) :
    ⟪vacuum r.K Δ,vector (magneticExtension r.K) Δ (doublet ht ht' i)⟫_ℝ =
      (2*t)^(-(2*Δ)) := by
  rw [vacuum,raw_inner h,vacuum_weight,inv_one,one_mul]
  have hl : Fin.append emptyWord.label (doublet ht ht' i).label =
      ![i,i] := by funext k; fin_cases k <;> rfl
  have he : Fin.append emptyWord.outer (doublet ht ht' i).point =
      ![position t,-position t] := by funext k; fin_cases k <;> rfl
  erw [hl,he,h.pair i i _ _ (opposite ht),ite_eq_left rfl]
  rw [interaction_radius,radius_antipodal,position_radius ht,neg_mul]

theorem gram (ht : 0 < t) (ht' : t < 1) (i j : Fin 2) :
    ⟪vector (magneticExtension r.K) Δ (doublet ht ht' i),
      vector (magneticExtension r.K) Δ (doublet ht ht' j)⟫_ℝ =
      r.K 4 ![j,j,i,i] (point ∘ frame (t^2:ℝ)) := by
  let a := doublet ht ht' i
  let b := doublet ht ht' j
  let L : Fin 4 → Fin 2 := Fin.append a.label b.label
  let X : Config 2 4 := Fin.append a.outer b.point
  have hi : Function.Injective X := a.joint_distinct b
  have hh := (r.conformal 4 L X hi).1 1 0 t (by simp) ht
  simp only [Matrix.one_mulVec,add_zero,Nat.cast_ofNat,neg_mul,Real.rpow_neg ht.le] at hh
  have hr := Crossing.interior_real (sq_pos_of_pos ht)
    (pow_lt_one₀ ht.le ht' (by decide : (2:ℕ) ≠ 0))
  have hp := Crossing.permute_four r.moments r.separated order ![j,j,i,i]
    _ (point_injective.comp hr.frame_injective)
  rw [raw_inner h,weight]
  change (t^(4*Δ))⁻¹ * r.K 4 L X = _
  rw [← hh]
  change r.K 4 L (t • X) = _
  have hl : L = ![j,j,i,i] ∘ order := labels ht ht' i j
  have hx : t • X = (point ∘ frame (t^2:ℝ)) ∘ order := placed ht ht' i j
  rw [hl,hx]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
