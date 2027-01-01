module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Match

/-! For a common early window, reduce coefficient comparison to the pairing of a single fixed activated list of total size at most the requested order. -/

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

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

set_option maxHeartbeats 800000 in
theorem Match.terms (ht : Match m H U j M D n a ℓ e h b c f g)
    (geo : Geometry m H r u δ) (hb : 0 ≤ b) (hh : options m H p k ≤ h)
    (h₁ : Room m H B k U j n) (h₂ : Room m H B k U' j n)
    (hs : Shared m H k (labels H U j) (labels H U' j) M D D')
    (hm : inside M B) (ha : a ≤ k) (hp : M.card + a ≤ p)
    (hf : Regular m H U j M D n f 0) (hg : Regular m H U' j M D' n g 0) :
    Terms ℓ (e+k) b c (slots h e ℓ n a)
      (jet (series m H U j M D f n) a) (jet (series m H U' j M D' g n) a) := by
  induction n generalizing j M D D' a f g with
  | zero =>
    have he := ht [] rfl (by rw [accepted]; trivial) (by rw [volume]; omega)
    simp only [volume,Nat.sub_zero] at he
    simp only [series,slots,zero_mul,zero_add,one_pow,mul_one]
    exact to_terms (Nat.le_add_right ..) hb he
  | succ n ih =>
    have eq := hs.eq geo.positive.le ha
    rw [hf.jet_eq,hg.jet_eq,← eq]
    refine (Terms.add _ ?_).increase
      (slots_active (active_bound ha hp geo.positive.le hh))
    intro V hv
    have hV : V ∈ active m H (labels H U' j) D' M a := eq ▸ hv
    have hn := next_inside geo h₁.large hm (active_mono ha hv)
    have h₃ : V ∈ branches m H (labels H U j) D M :=
      by rw [active_eq] at hv; exact (mem_filter.mp hv).1
    have h₄ : V ∈ branches m H (labels H U' j) D' M :=
      by rw [active_eq] at hV; exact (mem_filter.mp hV).1
    exact ih (ht.tail hv) h₁.tail h₂.tail (common_next h₁ h₂ hn) hn (by omega)
      (next_limit hv hp) (hf.tail h₃) (hg.tail h₄)

theorem Match.early (ht : Match m H U j M D n a ℓ e h b c f g)
    (geo : Geometry m H r u δ) (hb : 0 ≤ b) (hh : options m H p k ≤ h)
    (h₁ : Room m H B k U j n) (h₂ : Room m H B k U' j n)
    (hs : Shared m H k (labels H U j) (labels H U' j) M D D')
    (hm : inside M B) (ha : a ≤ k) (hp : M.card + a ≤ p)
    (hf : Regular m H U j M D n f 0) (hg : Regular m H U' j M D' n g 0) (hn : n ≤ ℓ+1) :
    Early ℓ (e+k) h b c
      (jet (series m H U j M D f n) a) (jet (series m H U' j M D' g n) a) :=
  (ht.terms geo hb hh h₁ h₂ hs hm ha hp hf hg).early (slots_code hn ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
