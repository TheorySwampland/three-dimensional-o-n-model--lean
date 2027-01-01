module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Far.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty


/-! Sufficient clearance around the packed graph permits the remote kernel to be used inside the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far

open MeasureTheory Network Network.Flow Module
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Flow.Slot (Mass)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ} {n : ℕ} {a : Spacing}
    {S : Set (Point 2)} (h : Window F u u 1 S a)
    (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (V : Values n (Mass F u))

open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {Z : ι → MvPowerSeries ι ℝ} (hn : n ≤ M)
    (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n) (o : F.Tables)
    {r : (ι → ℝ) → Table.Map F.Tone}
    (hr : AnalyticAt ℝ r 0) (hi : Initial.Place.Invariant F (Full.printed ψ η o r))
    (ho : ∀ y, Full.Open (h.layout y) (Fin.succ 0))

include hr hi ho

theorem point_congr {x z : Values n (Mass F u)}
    (hx : ∀ O, Mark.Book.Remote F O → pair (exteriorRead hn ψ hA hu η o r O) x =
      pair (exteriorRead hn ψ hA hu η o r O) z) (y : S) :
    read (h.atPoint η hA hu V (fun _ => x) y) (openTest hn ψ hA hu η o r) =
      read (h.atPoint η hA hu V (fun _ => z) y) (openTest hn ψ hA hu η o r) := by
  have hc := Full.chart hn ψ hA hu η o hr
  let U (x : Values n (Mass F u)) : Fin (1+1) → Values n (Mass F u) :=
    Fin.cons V (fun _ => x)
  have hh := Full.insert_remote hc hc hi (h.layout y) hA hu (Fin.succ 0)
    (U := U x) (V := U z) (by
      intro i hi
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact (hi (congrArg Fin.succ (Subsingleton.elim _ _))).elim)
    (ho y) hx
  have he := mem_kernel.mp hh _ (Full.exterior_empty F u)
  rw [pair_sub,sub_eq_zero,Full.read_empty hA hu η o hn ψ hr,Full.read_empty hA hu η o hn ψ hr] at he
  exact he

theorem annihilate (L : Dual ℝ (Jet ℂ n)) (x : Values n (Mass F u))
    (hx : ∀ O, Mark.Book.Remote F O → pair (exteriorRead hn ψ hA hu η o r O) x = 0) :
    functional h η hA hu V (openTest hn ψ hA hu η o r) L x = 0 := by
  let t := openTest hn ψ hA hu η o r
  have hh (y : S) := point_congr h η hA hu V hn ψ o hr hi ho (x := x) (z := 0)
    (fun O hO => by rw [hx O hO]; simp [pair,evaluate]) y
  have ht : L (read (h.column η hA hu V (fun _ => x)) t) =
      L (read (h.column η hA hu V (fun _ => 0)) t) := by
    have hs (w : Values n (Mass F u)) := (Average.read
      (f := fun y i => (a.val^3)⁻¹ • h.atPoint η hA hu V (fun _ => w) y i)
      (h.average η hA hu V (fun _ => w)) t L).2
    rw [hs,hs]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have he (w : Values n (Mass F u)) :
        read (fun i => (a.val^3)⁻¹ • w i) t = (a.val^3)⁻¹ • read w t := by
      simp only [read_eq,map_smul,Finset.smul_sum,_root_.smul_apply,smul_eq_mul,smul_smul]
    dsimp only
    rw [he,he,show read _ t = read _ t from hh y]
  exact (functional_apply h η hA hu V t L x).trans
    (ht.trans ((functional_apply h η hA hu V t L 0).symm.trans (map_zero _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far
end
