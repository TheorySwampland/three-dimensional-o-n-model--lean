module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One face price for the short inner cylinder and the full exterior at every temperature in the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row

open _root_.Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length)
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active surface innerLabels outerLabels)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (gluing)
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length_alternate pairing ports)
open Filter StatisticalMechanics
open Real (exp log)

set_option synthInstance.maxSize 1024

def Estimate : Prop :=
  ∃ K : ℕ → ℝ, (∀ q, 0 ≤ K q) ∧ ∀ {C ε : ℝ}, 0 < C → 0 < ε →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b u v t : ℕ+) (q L g : ℕ),
      2*R.val ≤ d.val → d.val ≤ C*R.val → 2*R.val ≤ a.val → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ u → u.val ≤ C*R.val →
      R ≤ v → v.val ≤ C*R.val → R ≤ t → t.val ≤ C*R.val →
      8 ∣ d.val → 8 ∣ a.val → 8 ∣ b.val → b ≤ u → b ≤ v →
      2 ≤ q → L = q*d.val-g → Odd g → t.val = 2*L+2*g →
      2*R.val ≤ d.val-g-1 → R.val ≤ L → R.val ≤ g →
        ∀ᶠ n in atTop, ∃ h : Matrix (Active d L n) (Active d L n) ℝ, h.PosDef ∧
          ∀ a' c' : ℕ+,
            let Z := Stretch.Single.value β d a' b c' L g n h
            let Z₄ := Balance.Optimize.price (Stretch.outer β d a u v L g n) h⁻¹
            Z^4 * Z₄ * Real.exp (8*d.val*((u.val-b.val : ℕ):ℝ)*t.val*Strip.Flat.pressure β) ≤
              Real.exp (2*(2*d+2*a : ℕ+).val*(2*u+2*v : ℕ+).val*t.val*Strip.Flat.pressure β +
                K q*((b.val:ℝ)+g)+ε*R.val)

set_option maxHeartbeats 1200000 in
theorem short :
    ∃ (K : ℕ → ℝ) (M : ℝ), (∀ q, 0 ≤ K q) ∧ 0 ≤ M ∧
    ∀ {C ε : ℝ}, 0 < C → 0 < ε →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b t : ℕ+) (q L g : ℕ),
      2*R.val ≤ d.val → d.val ≤ C*R.val → 2*R.val ≤ a.val → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ t → t.val ≤ C*R.val →
      8 ∣ d.val → 8 ∣ a.val → 8 ∣ b.val →
      2 ≤ q → L = q*d.val-g → Odd g → t.val = 2*L+2*g →
      2*R.val ≤ d.val-g-1 → R.val ≤ L → R.val ≤ g →
      ∀ᶠ n in atTop, ∃ h : Matrix (Active d L n) (Active d L n) ℝ, h.PosDef ∧
        Balance.Optimize.price (Stretch.inner β d a b b L g n) h *
          Balance.Optimize.price (Stretch.outer β d a b b L g n) h⁻¹ ≤
          (Strip.Flat.Z β n t (2*d+2*a) (4*b))^2 *
            Real.exp (64*K q*b.val+2*M*g+22*ε*R.val) := by
  obtain ⟨K,M,hK,hM,h⟩ := joint
  obtain ⟨_,_,hp⟩ := Strip.Pillow.bound
  refine ⟨K,M,hK,hM,?_⟩
  intro C ε hC hε
  filter_upwards [h hC hε,lift hC hε,hp hC hε] with R hR hL hP β d a b t q L g
    hd hD ha hA hb hB ht hT ed ea eb hq hl ho hs hcut hwide hg
  have hd' : R ≤ d := show R.val ≤ d.val by omega
  have ha' : R ≤ a := show R.val ≤ a.val by omega
  have hG : (g:ℝ) ≤ C*R.val :=
    le_trans (Nat.cast_le.mpr (show g ≤ t.val by omega)) hT
  have eg : Even (d.val-g-1) := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨(d.val-g-1)/2,by omega⟩
  have hq' := repeat_bound hd hT hl hs
  filter_upwards [hR β d a b q L g hd hD ha hA hb hB hg hG
      ⟨d.val/2,by omega⟩ ⟨a.val/2,by omega⟩ eg hcut hq hq' hl,
    hL β d a b b t L g hd' hD ha' hA hb hB hb hB ht hT ed ea eb eb hs hwide hg,
    hP β d a b b t hd' hD ha' hA hb hB hb hB ht hT] with n hn hL' hP'
  obtain ⟨w,hw,hpos,he⟩ := hL' _ hn
  refine ⟨w,hw,?_⟩
  have hy : 4*b = 2*b+2*b := by
    apply Subtype.ext
    change 4*b.val = 2*b.val+2*b.val
    omega
  rw [hy]
  exact account d a b t R L g (p := Strip.Flat.pressure β) (K := K q) (M := M) (ε := ε)
    hs (Strip.Flat.Z_pos ..) hP'.2.2.1 hpos he

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000 in
theorem estimate : Estimate := by
  obtain ⟨K,M,hK,hM,h⟩ := short
  refine ⟨fun q => 64*K q+2*M,fun q =>
    add_nonneg (mul_nonneg (by norm_num) (hK q)) (mul_nonneg zero_le_two hM),?_⟩
  intro C ε hC hε
  have he : 0 < ε/25 := by positivity
  obtain ⟨_,_,hp⟩ := Strip.Pillow.bound
  filter_upwards [h hC he,Stretch.estimate hC he,hp hC he] with R hs hx ht β d a b u v t q L g
    hd hD ha hA hb hB hu hU hv hV h₀ hT ed ea eb hbu hbv hq hl ho htime hcut hL hg
  have hd' : R ≤ d := show R.val ≤ d.val by omega
  have ha' : R ≤ a := show R.val ≤ a.val by omega
  filter_upwards [hs β d a b t q L g hd hD ha hA hb hB h₀ hT ed ea eb hq hl ho htime hcut hL hg,
    hx β d a b u v t hd' hD ha' hA hb hB hu hU hv hV h₀ hT hbu hbv,
    ht β d a u v t hd' hD ha' hA hu hU hv hV h₀ hT] with n hn hx' ht'
  obtain ⟨w,hw,hwc⟩ := hn
  refine ⟨w,hw,?_⟩
  intro a' c'
  let X := 64*K q*b.val+2*M*g+22*(ε/25)*R.val
  have hbnd := (hx' L g htime w X hwc a' c').2
  have hh := price_bound (L := X) (K := K q) (M := M) (b := b.val) (g := g)
    (ε := ε) (R := R.val) (Strip.Flat.Z_pos β n t (2*d+2*a) (2*u+2*v)) ht'.2.2.1 (hK q) hM (Nat.cast_nonneg _) (Nat.cast_nonneg _) rfl
  dsimp only
  rw [mul_right_comm]
  have hc := hbnd.trans hh
  simpa only [mul_assoc] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row
end
