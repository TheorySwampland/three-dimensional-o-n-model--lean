module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair.Lower

/-! Wick comparison on two separated insertions. The first matching
is the vacuum contribution with the precise inversion weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open NonGaussian NonGaussian.Pairing
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (emptyWord vacuum raw_inner vacuum_weight)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ p t : ℝ} {x y : Magnetic K Δ}
    {n : ℕ} {z : Config 2 n} {i : Fin 3}

def UnitVacuum (K : Kernel 2) (Δ : ℝ) : Prop :=
  ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1

theorem unitVacuum {P : FieldLaw 2} (h : Dose.Leg.Geometry (Reheat.componentKernel P) Δ) :
    UnitVacuum (Reheat.componentKernel P) Δ := by
  rw [UnitVacuum,vacuum,raw_inner h,vacuum_weight,inv_one,one_mul]
  let l : Fin 0 → Fin 2 := Fin.append emptyWord.label emptyWord.label
  let x : Config 2 0 := Fin.append emptyWord.outer emptyWord.point
  have hi : Function.Injective x := fun i => Fin.elim0 i
  change Reheat.componentKernel P 0 l x = 1
  unfold Reheat.componentKernel Equator.Magnetic.kernel
  rw [ite_eq_left hi]
  exact (show Tendsto (fun j => FirstZero.Ball.RealWord (P.map (fun ω => Real.sqrt 2 • ω)) l
    (Critical.Rotation.probes x j)) atTop (𝓝 1) by
      simp [FirstZero.Ball.RealWord,mixedMoment]).limUnder_eq

def edge (Δ : ℝ) (i j : Fin 2) (u v : Point 2) : ℝ :=
  if i = j then Collision.powerKernel Δ u v else 0

def prefactor (Δ : ℝ) (z : Config 2 2) : ℝ := (∏ i, radius (z i) ^ (2*Δ))⁻¹

variable {w u : Config 2 2} (h : Dose.Leg.Geometry K Δ) (l m : Fin 2 → Fin 2)

include h

theorem inside (hw : Good w) :
    ⟪vacuum K Δ,state (magneticExtension K) Δ l w⟫_ℝ =
      edge Δ (l 0) (l 1) (w 0) (w 1) := by
  rw [vacuum,state,dite_eq_left hw,raw_inner h,vacuum_weight,inv_one,one_mul]
  have hl : Fin.append emptyWord.label (hw.word l).label =
      ![l 0,l 1] := by funext k; fin_cases k <;> rfl
  have he : Fin.append emptyWord.outer (hw.word l).point =
      ![w 0,w 1] := by funext k; fin_cases k <;> rfl
  erw [hl,he]
  exact h.pair _ _ _ _ (hw.1.ne (by decide))

theorem outside (hw : Good w) :
    ⟪state (magneticExtension K) Δ l w,vacuum K Δ⟫_ℝ =
      prefactor Δ w * edge Δ (l 0) (l 1) (inversion (w 0)) (inversion (w 1)) := by
  rw [vacuum,state,dite_eq_left hw,raw_inner h]
  have hl : Fin.append (hw.word l).label emptyWord.label =
      ![l 0,l 1] := by funext k; fin_cases k <;> rfl
  have he : Fin.append (hw.word l).outer emptyWord.point =
      ![inversion (w 0),inversion (w 1)] := by funext k; fin_cases k <;> rfl
  erw [hl,he]
  exact congrArg (prefactor Δ w * ·)
    (h.pair _ _ _ _ (Radial.inv_injective.ne (hw.1.ne (by decide))))

omit h in
def bridge (Δ : ℝ) (l m : Fin 2 → Fin 2) (w u : Config 2 2) : ℝ :=
  prefactor Δ w *
    (edge Δ (l 0) (m 0) (inversion (w 0)) (u 0) * edge Δ (l 1) (m 1) (inversion (w 1)) (u 1) +
     edge Δ (l 0) (m 1) (inversion (w 0)) (u 1) * edge Δ (l 1) (m 0) (inversion (w 1)) (u 0))

theorem wick (hs : Sphere.Separated K Δ) (hw : Good w) (hu : Good u) :
    ⟪state (magneticExtension K) Δ l w,state (magneticExtension K) Δ m u⟫_ℝ ≤
      ⟪state (magneticExtension K) Δ l w,vacuum K Δ⟫_ℝ *
        ⟪vacuum K Δ,state (magneticExtension K) Δ m u⟫_ℝ + bridge Δ l m w u := by
  rw [inside h m hu,outside h l hw,state,dite_eq_left hw,state,dite_eq_left hu,raw_inner h]
  let a := hw.word l
  let b := hu.word m
  let L : Fin 4 → Fin 2 := Fin.append a.label b.label
  let C : Config 2 4 := Fin.append a.outer b.point
  have hh := hs L (x := C) (a.joint_distinct b)
  rw [pairSum_four,wickSum] at hh
  refine (mul_le_mul_of_nonneg_left hh (inv_pos.mpr (a.scale_pos Δ)).le).trans_eq ?_
  rw [bridge,mul_assoc (prefactor Δ w),← mul_add,← add_assoc (_ * _) (_ * _) (_ * _)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair
end
