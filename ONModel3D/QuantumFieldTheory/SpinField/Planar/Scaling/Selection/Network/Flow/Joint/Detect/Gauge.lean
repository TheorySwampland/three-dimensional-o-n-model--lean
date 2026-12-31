module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Tiny
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame

/-! Two pairs differing at the first radius recover the ratio
at an arbitrary period. Its lifted powers recover every charge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Critical Filter
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Selection.Return.Local
open Smooth (Available Label Region separated kernel)
open Letter.Period.Magnetic.Short
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Separated (project)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (u : Fields a α) (M : ℕ)
    {κ J : Type} {H : Frame κ} [CommRing J] [Algebra ℝ J]
    {φ ψ : Letter.Period.Separated.Quotient a.drift M →ₐ[ℝ] J}

local notation "χ" => u.charge M
local notation "π₀" => project a.drift M
local notation "U" => u.read (J := Letter.Period.Separated.Quotient a.drift M) M π₀
local notation "B" => QuotientRing (Fin r) a.drift M

theorem unit_charge (x : ℝ) (hx : 0 < x) : IsUnit (π₀ (χ x)) :=
  ((Power.unit u.ratio (width m : ℝ) hx).map (a.eval M)).map π₀

private theorem gauge_cancel {R J : Type} [CommRing R] [Algebra ℝ R]
    [CommRing J] [Algebra ℝ J] (f g : R →ₐ[ℝ] J) {a b : R} (hb : IsUnit b)
    (h₀ : f (b*b) = g (b*b)) (h₁ : f (a*b*b) = g (a*b*b)) : f a = g a := by
  rw [mul_assoc,map_mul f,map_mul g,h₀] at h₁
  exact ((hb.mul hb).map g).mul_left_inj.mp h₁

theorem charge_eq (hb : H.period = (width m : ℝ))
    (h : reads φ ψ U H) (x : ℝ) : φ (π₀ (χ x)) = ψ (π₀ (χ x)) := by
  have ht := (fine H).const_mul H.protect
  have hv : Tendsto (fun n => H.protect * (H.finer n).val + H.protect * (H.finer n).val)
      atTop (𝓝 0) := by simpa only [mul_zero,add_zero] using ht.add ht
  obtain ⟨n,hn,hn'⟩ := ((hv.eventually_lt_const one_pos).and
    ((ht.comp (tendsto_add_atTop_nat 1)).add ht |>.eventually_lt_const
      (show H.protect*0 + H.protect*0 < 1 by rw [mul_zero,add_zero]; exact one_pos))).exists
  have hp (k : ℕ) (hk : H.protect * (H.finer k).val + H.protect * (H.finer n).val < 1) :
      φ (π₀ (χ (H.finer k).val) * π₀ (χ (H.finer n).val)) =
      ψ (π₀ (χ (H.finer k).val) * π₀ (χ (H.finer n).val)) := by
    rw [← u.couple (J := Letter.Period.Separated.Quotient a.drift M) M π₀ (u.projected M)]
    refine h _ (Nat.succ_ne_zero _) (Frame.couple_plain _ _) (Frame.couple_legal hk) ?_
    intro i
    simp only [Frame.couple]
    split
    · exact Slot.tuned_of_power H (lattice H k)
    · exact Slot.tuned_of_power H (lattice H n)
  have h₀ := hp n hn
  have h₁ := hp (n+1) hn'
  have he : (H.finer (n+1)).val = H.period⁻¹ * (H.finer n).val := by
    change (H.period^(n+1))⁻¹ = H.period⁻¹ * (H.period^n)⁻¹
    rw [pow_succ,mul_inv_rev]
  rw [he,u.charge_mul M _ (inv_pos.mpr H.period_pos) _ (H.finer n).property,
    hb,u.charge_radix,map_mul π₀] at h₁
  have hunit := unit_charge u M _ (H.finer n).property
  have hr := gauge_cancel (R := Letter.Period.Separated.Quotient a.drift M) φ ψ hunit h₀ h₁
  exact scalar (a.eval_tail M) (φ := φ.comp π₀) (ψ := ψ.comp π₀)
    (t := u.ratio) hr (fun z => x ^ Power.degree (width m : ℝ) z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
