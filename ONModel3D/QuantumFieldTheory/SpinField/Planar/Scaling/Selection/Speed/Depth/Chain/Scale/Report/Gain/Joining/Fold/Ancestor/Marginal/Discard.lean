module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Extensive


/-! An error is controlled modulo functions of the exterior. Work on the coarse word before lifting to a joint experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A I : Type} {m N n s r d k : ℕ} {u : Site} {M D B c δ : ℝ}

def Away (g : Word A N → ℝ) : Prop :=
  ReadsOn (fun i : ↥(box N) => i.val ∉ box (N/4)) g

def Discard [Fintype A] (p : Law (Word A N)) (k : ℕ) (M : ℝ)
    (f : Word A N → ℝ) : Prop :=
  ∃ g, Away g ∧ Moment p k M (fun x => f x - g x)

variable [Fintype A] {p : Law (Word A N)} {f g : Word A N → ℝ}

theorem Discard.of_moment (h : Moment p k M f) : Discard p k M f :=
  ⟨0,fun _ _ _ => rfl,by simpa only [Pi.zero_apply,sub_zero] using h⟩

theorem Discard.of_away (hf : Away f) (hM : 0 ≤ M) : Discard p k M f :=
  ⟨f,hf,Moment.uniform _ _ hM (by simp [hM])⟩

theorem Discard.mono (h : Discard p k M f) (e : M ≤ B) : Discard p k B f :=
  let ⟨v,hv,hf⟩ := h
  ⟨v,hv,hf.mono e⟩

theorem Discard.smul (h : Discard p k M f) (c : ℝ) :
    Discard p k (|c| * M) (c • f) := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨c • g,fun x y he => congrArg (c • ·) (hg x y he),?_⟩
  simpa only [Pi.smul_apply,smul_eq_mul,mul_sub] using
    h.mul (g := fun _ => c) (abs_nonneg c) (fun _ => le_rfl)

theorem Discard.sub (h : Discard p k M f) (h' : Discard p k B g) (hk : 0 < k) :
    Discard p k (2*(M+B)) (f-g) := by
  obtain ⟨a,ha,hf⟩ := h
  obtain ⟨b,hb,hg⟩ := h'
  refine ⟨a-b,fun x y he => congrArg₂ (· - ·) (ha x y he) (hb x y he),?_⟩
  exact (hf.sub hg hk).dom fun x => le_of_eq (congrArg abs (sub_sub_sub_comm ..))

theorem Discard.sum (T : Finset I) {f : I → Word A N → ℝ} (hk : 0 < k)
    (hM : 0 ≤ M) (h : ∀ i ∈ T, Discard p k M (f i)) :
    Discard p k (T.card*M) (∑ i ∈ T, f i) := by
  choose! g hg he using h
  refine ⟨∑ i ∈ T, g i,?_,?_⟩
  · intro x y ht
    rw [Finset.sum_apply,Finset.sum_apply]
    exact sum_congr rfl fun i hi => hg i hi x y ht
  simp only [Finset.sum_apply,← sum_sub_distrib]
  exact Moment.sum T (F := fun i x => f i x - g i x) hk hM he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal
end
