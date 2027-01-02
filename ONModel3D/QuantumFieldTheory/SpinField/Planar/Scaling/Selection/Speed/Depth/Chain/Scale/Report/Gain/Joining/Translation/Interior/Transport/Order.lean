module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Leak

/-! After convolution with the moving letters, the same ordinary defect occurs at every degree. No derivatives of the letters enter the defect itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Finset MeasureTheory Filter
open Acceleration.Support (Fiber Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Shield.Frontier.Letter.Activation.Record
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site}
    {a β χ : Wide} {z : Site}

local notation "Obs" => Table.Map (Fiber F u r X)
set_option maxHeartbeats 1100000

theorem interchange (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), f i j (n-i-j)) =
      ∑ j ∈ range (n+1), ∑ i ∈ range (n-j+1), f i j (n-j-i) := by
  refine (triangular_response n f).symm.trans (Eq.trans ?_
    (triangular_response n fun j i k => f i j k))
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hu := mem_range.mp hj
  rw [show d + 1 - 1 - j = d-j by omega,show d - (d-j) = j by omega]

variable {U : ℝ → ∀ i : ↥V, Space F v r {i.val}}
    (hU : ∀ i, AnalyticAt ℝ (fun t => U t i) 0)


include hU in
theorem collect_defect (β χ : Wide) (l : List ↥V) (A : ℕ → Obs →L[ℝ] Obs)
    {f g : ℝ → Obs} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (n : ℕ) (w : Fiber F u r X) :
    (∑ k ∈ range (n+1),
        Arc.coeff 0 (fun t => collect β χ (U t) l (A k (f t))) (n-k) w) -
      Arc.coeff 0 (fun t => collect β χ (U t) l (deriv g t)) n w =
    ∑ j ∈ range (n+1), Arc.coeff 0 (fun t => collect (u := u) (X := X) β χ (U t) l) j
      (rowDefect A f g (n-j)) w := by
  let R := fun t => collect (u := u) (X := X) β χ (U t) l
  have hs (H : ℝ → Obs) (hh : AnalyticAt ℝ H 0) (m : ℕ) :
      Arc.coeff 0 (fun t => collect β χ (U t) l (H t)) m w =
        ∑ j ∈ range (m+1), Arc.coeff 0 R j (Arc.coeff 0 H (m-j)) w := by
    rw [collect_coeff hU β χ l hh m,← Table.eval_apply,map_sum]
    rfl
  have hh (k m : ℕ) :
      Arc.coeff 0 (fun t => collect β χ (U t) l (A k (f t))) m w =
        ∑ j ∈ range (m+1), Arc.coeff 0 R j (A k (Arc.coeff 0 f (m-j))) w := by
    rw [hs (fun t => A k (f t)) (((A k).analyticAt _).comp hf)]
    exact sum_congr rfl fun j _ => by rw [moving_linear hf (A k)]
  simp only [hh,hs _ hg.deriv,moving_slope hg]
  rw [interchange n fun k j m => Arc.coeff 0 R j (A k (Arc.coeff 0 f m)) w,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  change _ = Table.eval w (Arc.coeff 0 R j (rowDefect A f g (n-j)))
  rw [rowDefect,map_sub,map_sub,map_sum,map_sum]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
