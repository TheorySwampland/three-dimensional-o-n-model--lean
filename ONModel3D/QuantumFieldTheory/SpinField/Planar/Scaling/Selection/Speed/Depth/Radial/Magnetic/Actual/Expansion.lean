module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Comparison

/-! Recenter one actual expansion along every tested position.
The spatial degree of the remainder can depend on the required order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Filter Asymptotics Reference Meet Meet.Trajectory Meet.Reading
open Meet.Weight (actual)
open Chain.Scale.Report (gap)

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {l f : Filter ℕ}
    {w a J : ℕ → ℝ} {F : ℕ → Row (Test.tests A) X}

namespace Row

def Estimates (l : Filter ℕ) (a : ℕ → ℝ) (F : ℕ → Row (Test.tests A) X)
    (v : ℕ → ℤ → X) (u : ℕ → ℤ → Test.Dual A) : Prop :=
  ∀ i : Position l a, ∀ N : ℕ, ∃ k ≥ N, ∃ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ s in l,
    Test.Spatial (u s (i.val s) - jet (fun t => (F (move (i.val t) t)).terms)
      k (fun t => v t (i.val t)) s) m (C * a s ^ N)

theorem interior (hw : PositiveScale f w) (hJ : Depth.Common f w J) (hl : l ≤ f)
    (ha : PositiveScale l a) (hb : window a =O[l] window w) :
    Large l a (actual w J) := by
  obtain ⟨h₁,h₂,_⟩ := Weight.separation hw hJ.nonneg hJ.room
  exact (Weight.Room.of_little ha (hb.trans_isLittleO (h₁.mono hl))
    (h₂.mono hl) (.of_forall fun _ => Real.sqrt_nonneg _)).interior

theorem Estimates.expands {v : ℕ → ℤ → X} {u : ℕ → ℤ → Test.Dual A}
    (h : Estimates l a F v u) (ha : PositiveScale l a) (hn : Large l a (actual w J)) :
    Expands l a (rows w J F) v u := by
  intro i N
  obtain ⟨k,hk,m,C,_,he⟩ := h i N
  refine ⟨k,hk,IsBigO.of_bound (Test.factor m * C) ?_⟩
  filter_upwards [he,ha.pos,hn.inside ha i] with s hs hp hi
  rw [Real.norm_of_nonneg (pow_nonneg hp.le _),mul_assoc]
  simp only [jet,rows,index,ite_eq_left hi]
  exact hs.norm

end Row

variable [MeasurableSpace A] [BorelSpace A] {b m : ℕ} {K : Channel b A}
    {u : Letters A} {κ : ℝ} {D : Detector A X} {p z : ℕ → ℤ → Letters A}
    {c : Letter.Pattern A → ℝ}

theorem Linked.endpoint (h : Linked l w m K u κ D p z)
    (hw : PositiveScale f w) (hJ : Depth.Common f w J) (hl : l ≤ f)
    (hc : ∀ x, 0 < c x) (hcost : Priced c)
    (he : Row.Estimates l (size D p z w m) F (gap D p z) h.change) :
    let Z₀ := Test.samples h.lower h.source.floor
    let t := Row.base Z₀ (Row.rows w J F) (D.pull K)
    Layer.Comparison l (size D p z w m) Z₀ cubes t p ∧
      ObservedTable.Control l (size D p z w m) Z₀ cubes p c :=
  ⟨h.comparison (he.expands h.positive (Row.interior hw hJ hl h.positive h.length)),
    h.control _ hc hcost⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end
