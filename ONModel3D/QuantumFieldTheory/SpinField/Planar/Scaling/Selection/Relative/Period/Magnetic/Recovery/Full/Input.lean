module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Wider

/-! Transfer the same child placement from a smaller input support to the full alphabet space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Slot (Mass point)
open Initial (Tested)
open Initial.Place (blank)
open Mark.Orbit (push)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3 Signed)
open scoped Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {q u : ℝ}
    (h : q ≤ u) (η : Wide)

open Placement (Layout)
open Local (multiply)
open UniqueCFT.Rigidity.Arc (Jet)

variable {v : ℝ} {k n : ℕ} (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (L : Layout F u v k) (T : Layout F q v k)
    (hc : T.center = L.center) (hs : T.scale = L.scale)

include hc hs

theorem widen_input (Y : Fin k → Mass F q) :
    L.product η hA hu (fun i => widen h η (Y i)) =
      T.product η hA (h.trans_lt hu) Y := by
  have ha : Seed.Normal (fun x => L.product η hA hu (fun i => widen h η (x i))) := by
    intro t y i
    have he (a : Mass F q) : (fun l => widen h η (Function.update y i a l)) =
        Function.update (fun l => widen h η (y l)) i (widen h η a) := by
      funext l
      by_cases hl : l = i <;> simp [hl]
    simp_rw [he]
    obtain ⟨p,hp⟩ := Initial.product_tested L η hA hu (fun l => widen h η (y l)) i t
    obtain ⟨b,hb⟩ := reprice_tested h (le_refl η.val) p
    exact ⟨b,fun a => (hp _).trans (hb a)⟩
  refine Seed.Normal.ext η ha (Seed.product_normal T η hA (h.trans_lt hu)) (fun x => ?_) Y
  simp only [Function.comp_def,widen_point]
  rw [L.product_point,T.product_point]
  refine congrArg (point η) (Subtype.ext (congrArg Placement.stack (funext fun i => ?_)))
  rw [Layout.families,Layout.families,hc,hs]
  rfl

theorem widen_jet (Y : Fin k → Values n (Mass F q)) :
    multiply n (L.product η hA hu) (fun i j => widen h η (Y i j)) =
      multiply n (T.product η hA (h.trans_lt hu)) Y := by
  funext j
  refine sum_congr rfl fun a _ => congrArg (_ • ·) ?_
  exact widen_input h η hA hu L T hc hs (fun i => Y i (a i))

def smaller (h : q ≤ u) (L : Layout F u v k) : Layout F q v k where
  center := L.center
  scale := L.scale
  small := L.small
  period := L.period
  inside i := (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (L.scale i).property.le)).trans
    (L.inside i)
  apart i j hij := (add_le_add (mul_le_mul_of_nonneg_left h (L.scale i).property.le)
    (mul_le_mul_of_nonneg_left h (L.scale j).property.le)).trans (L.apart i j hij)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
