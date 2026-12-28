module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Sector

/-! Wall contests for pairs averaged over the four spin turns.
The geometry and zero means come from the original preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Wall (Pair vacuum)
open Mixing (average averaged average_depends)
open Selection.Threshold (Fiber)
open Axial (far)
open Signed (Label Sector)
open Wall.Separation

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι}

theorem of_mixed {G : ι → Γ → Pair} {A : ι → Finset Site} {k : Γ}
    (h : Patch.Contest l G k A)
    (hm : ∀ a, a ≠ 0 → a ≠ k →
      Patch.Mixed l (fun z c => averaged (G z c)) a k ∧
      Patch.Mixed l (fun z c => averaged (G z c)) k a) :
    Patch.Contest l (fun z c => averaged (G z c)) k A := by
  refine ⟨?_,?_,?_,hm⟩
  · intro i
    change average (G i 0).X = 1 ∧ average (G i 0).Y = 1
    rw [(h.unit i).1,(h.unit i).2,average_one]
    exact ⟨rfl,rfl⟩
  · exact fun a => (h.support a).mono fun _ hi => ⟨average_depends hi.1,average_depends hi.2⟩
  · intro a ha
    exact ⟨(h.mean a ha).1.congr fun _ => (mean _).symm,
      (h.mean a ha).2.congr fun _ => (mean _).symm⟩

variable {N : ι → ℕ} {m : ℕ} {P : Fiber} {t : ℝ}
  {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N}
  {H : Sector P Γ} {Y : H.Family C R} {k : Label Γ}

def experiments (H : Sector P Γ) (Y : H.Family C R) (k : Label Γ) (m : ℕ)
    (z : ℕ × ι) (a : Γ) : Pair := averaged (H.experiments Y k m z a)

theorem target (z : ℕ × ι) : experiments H Y k m z k.val = averaged ((Y k).Q (far m,z)) :=
  congrArg averaged (H.target _ _ _ _)

private theorem read (hn : Tendsto N l atTop)
    (hr : Readout l N (P.bottom (H.charge k)) (Y k).K m (fun z => (Y k).Q (far m,z)))
    (a : Label Γ) :
    Readout l N (P.bottom (H.charge a)) (Y a).K m (fun z => H.experiments Y k m z a.val) := by
  by_cases ha : a = k
  · subst a
    simpa only [H.target] using hr
  have he : a.val ≠ k.val := fun h => ha (Subtype.ext h)
  simpa only [Sector.experiments,lineup,ite_eq_right he,dite_eq_left a.property] using
    sparse_readout hn (P.bottom (H.charge a)) (Y a).K m

theorem contest (Y : H.Family C R) (hn : Tendsto N l atTop)
    (ht : 0 < t) (h : Invariant C (H.charge k)) :
    ∀ᶠ m in atTop, ∀ w : Filter (ℕ × ι), w ≤ atTop.curry l →
      Patch.Contest w (experiments H Y k m) k.val (fun z => box ⌊t * N z.2⌋₊) := by
  filter_upwards [H.contest Y k hn ht,readout (Y k).inner (Y k).outer,h] with m hm hr hi w hw
  refine restrict (of_mixed (hm _ le_rfl) ?_) hw
  intro a ha he
  let c : Label Γ := ⟨a,ha⟩
  have hne : H.charge c ≠ H.charge k := fun e => he (congrArg Subtype.val (H.distinct e))
  have hg (d : Label Γ) := (Y d).retained.grounded hn (Y d).point
  have hs := read hn hr
  exact ⟨zero (hs c) (hs k) hn (hg c) (hg k) (.inr hi) hne,
    zero (hs k) (hs c) hn (hg k) (hg c) (.inl hi) hne.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Average
end
