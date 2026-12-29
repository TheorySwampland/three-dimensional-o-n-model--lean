module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.DLR
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Remote.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sum

/-! A controlled reading satisfying every site equation annihilates
finite tests in a sufficiently high physical energy band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit Filter Stress
open Equator.Rigid (normalizedKernel)
open Letter.Packet (Controlled)
open Letter.Packet.Field (Model)
open Stress.Insertion.Radial (Band)
open LocalTest (regular eliminate)
open scoped ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}

theorem kill_table (v : Model Q Δ m A) (w : Module.Dual ℝ (regular v.fixed))
    (hc : Controlled w) (hw : ∀ i f, w (eliminate v.estimates i f) = w f) :
    ∃ B : ℝ, ∀ (n : ℕ) (f : (↥(box n) → A) → ℝ) (x : regular v.fixed),
      x.val = (Hilbert.tests v.q).expand (box n) f →
      (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ →
      w x = 0 := by
  obtain ⟨k,p,hp,C,hC,hbound⟩ := hc
  obtain ⟨M,_,hremote⟩ := remote_size v k p hp 1
  let a := 1+3*(k+1)
  refine ⟨(a:ℝ)*(p:ℝ),?_⟩
  intro n f x hx hf
  let H := M*(16*((n:ℝ)+1))^a*‖f‖
  have ht : Tendsto (fun D : ℕ => (C*H)/(D:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply norm_eq_zero.mp
  refine le_antisymm (ge_of_tendsto ht ?_) (norm_nonneg _)
  filter_upwards [eventually_ge_atTop (16*(n+1))] with D hD
  let y := exteriorRegular v.estimates (box D) x
  have hy : y.val = (condExpL2 ℝ ℝ (exterior_le (A := A) D)
      ((Hilbert.tests v.q).expand (box n) f) : Hilbert v.q) := by
    apply Lp.ext
    have hy := exteriorRegular_ae v.estimates (box D) x
    rw [hx] at hy
    exact hy.trans (exteriorProject_ae (box D) _).symm
  have hread : w y = w x := reading_exterior v.estimates w hw (box D) x
  rw [← hread, mul_div_assoc]
  refine (hbound y).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [hy]
  simpa only [H,a,pow_one] using hremote n D hD f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
