module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Drawn

/-! For unions of the swept disks both contact points are
realized by the endpoints. For intersections the roles of the poles
are reversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Real

def extrema (b u : ℝ) (P : ℝ → Prop) := P b ∧ (P (b-u) ∨ P (b+u))

def MeetsAt (θ d r : ℝ) (f : (ℝ → Prop) → Prop) (x : ℂ) :=
  Meets f (fun u => post θ d u r) (size θ d r) x

variable {θ d r b u : ℝ} {f : (ℝ → Prop) → Prop}

theorem outer_hits (h : Data θ d r) (hu : u ∈ Ioc 0 π)
    (hs : ∀ P, f P → ∃ v ∈ band b u, P v)
    (he : ∀ P : ℝ → Prop, P b ∨ (P (b-u) ∧ P (b+u)) → f P) :
    MeetsAt θ d r f ((convexChart θ d b u).start r) ∧
    MeetsAt θ d r f ((convexChart θ d b u).finish r) := by
  let p := front θ d b 0 r
  let q := back θ d b u r
  have hp : 0 ≤ p := (h.exit_pos (b+0) b).le
  have hq : 0 ≤ q := (h.exit_pos (b+u) (b+π)).le
  have ha : score θ d r (p • unit b) b = 0 := by
    simpa only [add_zero] using front_eq h b 0
  have hb : score θ d r (-q • unit b) (b+u) = 0 := back_eq h b u
  change MeetsAt θ d r f (p • unit b) ∧ MeetsAt θ d r f (-q • unit b)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hf
    obtain ⟨v,hv,hh⟩ := hs _ hf
    exact (not_lt_of_ge ((score_order h hu hv hp).2.1.trans ha.le)) hh
  · exact he _ (.inl ha.ge)
  · intro hf
    obtain ⟨v,hv,hh⟩ := hs _ hf
    exact (not_lt_of_ge ((score_order h hu hv hq).2.2.2.trans hb.le)) hh
  exact he _ (.inr ⟨(ends_equal θ d r (-q) b u |>.trans hb).ge,hb.ge⟩)

theorem inner_hits (h : Data θ d r) (hu : u ∈ Ioc 0 π)
    (hs : ∀ P, f P → extrema b u P)
    (he : ∀ P : ℝ → Prop, (∀ v ∈ band b u, P v) → f P) :
    MeetsAt θ d r f ((concaveChart θ d b u).start r) ∧
    MeetsAt θ d r f ((concaveChart θ d b u).finish r) := by
  let p := front θ d b u r
  let q := back θ d b 0 r
  have hp : 0 ≤ p := (h.exit_pos (b+u) b).le
  have hq : 0 ≤ q := (h.exit_pos (b+0) (b+π)).le
  have ha : score θ d r (p • unit b) (b+u) = 0 := front_eq h b u
  have hb : score θ d r (-q • unit b) b = 0 := by
    simpa only [add_zero] using back_eq h b 0
  change MeetsAt θ d r f (p • unit b) ∧ MeetsAt θ d r f (-q • unit b)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hf
    exact (hs _ hf).2.elim (not_lt_of_ge ((ends_equal θ d r p b u).trans ha).le)
      (not_lt_of_ge ha.le)
  · exact he _ fun _ hv => ha.ge.trans (score_order h hu hv hp).1
  · exact fun hf => (not_lt_of_ge hb.le) (hs _ hf).1
  exact he _ fun _ hv => hb.ge.trans (score_order h hu hv hq).2.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
