module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.History

/-! Restrict the coefficient recursion to choices consuming at most the remaining order. No analyticity is needed at invalid terminal positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

variable {f g : Leaf} {t : ℂ}

def Regular (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (M : Finset Site)
    (D : Finset (Finset Site)) (n : ℕ) (f : Leaf) (t : ℂ) :=
  ∀ L : History, L.length = n → accepted m H U j M D L → AnalyticAt ℂ (f L) t

theorem Regular.tail (h : Regular m H U j M D (n+1) f t)
    (hv : V ∈ branches m H (labels H U j) D M) :
    Regular m H U (j+1) (nextMark m M V) (remainder m H U j M V) n (push f V) t :=
  fun L hl ha => h (V :: L) (by rw [List.length_cons,hl]) (by rw [accepted]; exact ⟨hv,ha⟩)

theorem Regular.analytic (h : Regular m H U j M D n f t) :
    AnalyticAt ℂ (series m H U j M D f n) t := by
  induction n generalizing j M D f with
  | zero =>
    rw [series]
    exact h [] rfl (by rw [accepted]; trivial)
  | succ n ih =>
    rw [series]
    exact Finset.analyticAt_sum _ fun V hv => (analyticAt_id.pow _).mul (ih (h.tail hv))

theorem Regular.jet_eq (h : Regular m H U j M D (n+1) f 0) (k : ℕ) :
    jet (series m H U j M D f (n+1)) k =
      ∑ V ∈ active m H (labels H U j) D M k,
        jet (series m H U (j+1) (nextMark m M V) (remainder m H U j M V)
          (push f V) n) (k-size V) := by
  rw [series,jet_sum (branches m H (labels H U j) D M)
    (fun V => (fun t : ℂ => t ^ size V) * series m H U (j+1) (nextMark m M V)
      (remainder m H U j M V) (push f V) n) (fun V hv =>
    (analyticAt_id.pow _).mul (h.tail hv).analytic),active_eq,sum_filter]
  exact sum_congr rfl fun V hv => Attach.shift_order (h.tail hv).analytic (size V) k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
