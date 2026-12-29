module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Lift

/-! The same weight on the sixteen active faces controls the two short-period traces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Filter StatisticalMechanics
open Balance.Heat.Board.Pillow (Active)
set_option synthInstance.maxSize 1024

set_option maxHeartbeats 1200000 in
theorem short :
    ∃ (K : ℕ → ℝ) (M : ℝ), (∀ q, 0 ≤ K q) ∧ 0 ≤ M ∧
    ∀ {C ε : ℝ}, 0 < C → 0 < ε →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (d a b t : ℕ+) (q L g : ℕ),
      2*R.val ≤ d.val → d.val ≤ C*R.val → 2*R.val ≤ a.val → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ t → t.val ≤ C*R.val →
      8 ∣ d.val → 8 ∣ a.val → 8 ∣ b.val →
      2 ≤ q → L = q*d.val-g → Odd g → t.val = 2*L+2*g →
      2*R.val ≤ d.val-g-1 → R.val ≤ L → R.val ≤ g →
      ∀ᶠ n in atTop, ∃ h : Matrix (Active d L n) (Active d L n) ℝ, h.PosDef ∧
        Balance.Optimize.price (Stretch.inner d a b b L g n) h *
          Balance.Optimize.price (Stretch.outer d a b b L g n) h⁻¹ ≤
          (Flat.Z n t (2*d+2*a) (4*b))^2 *
            Real.exp (64*K q*b.val+2*M*g+22*ε*R.val) := by
  obtain ⟨K,M,hK,hM,h⟩ := joint
  obtain ⟨_,_,hp⟩ := Thermal.Pillow.bound
  refine ⟨K,M,hK,hM,?_⟩
  intro C ε hC hε
  filter_upwards [h hC hε,lift hC hε,hp hC hε] with R hR hL hP d a b t q L g
    hd hD ha hA hb hB ht hT ed ea eb hq hl ho hs hcut hwide hg
  have hd' : R ≤ d := show R.val ≤ d.val by omega
  have ha' : R ≤ a := show R.val ≤ a.val by omega
  have hG : (g:ℝ) ≤ C*R.val :=
    le_trans (Nat.cast_le.mpr (show g ≤ t.val by omega)) hT
  have eg : Even (d.val-g-1) := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨(d.val-g-1)/2,by omega⟩
  have hq' := repeat_bound hd hT hl hs
  filter_upwards [hR d a b q L g hd hD ha hA hb hB hg hG
      ⟨d.val/2,by omega⟩ ⟨a.val/2,by omega⟩ eg hcut hq hq' hl,
    hL d a b b t L g hd' hD ha' hA hb hB hb hB ht hT ed ea eb eb hs hwide hg,
    hP d a b b t hd' hD ha' hA hb hB hb hB ht hT] with n hn hL' hP'
  obtain ⟨w,hw,hpos,he⟩ := hL' _ hn
  refine ⟨w,hw,?_⟩
  have hy : 4*b = 2*b+2*b := by
    apply Subtype.ext
    change 4*b.val = 2*b.val+2*b.val
    omega
  rw [hy]
  exact account d a b t R L g (p := Flat.pressure) (K := K q) (M := M) (ε := ε)
    hs (Flat.Z_pos ..) hP'.2.2.1 hpos he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
