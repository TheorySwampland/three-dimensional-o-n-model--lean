module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! # A nested ultrafilter and fixed finite support in each row -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter UniqueCFT.Entropy
open scoped Topology
open Equator.Plane (block block_mono layer)

/-- Apply the inner volume and digit ultrafilter at each fixed outer index. -/
def nested (U : Ultrafilter ℕ) (W : Ultrafilter (ℕ × ℕ)) : Ultrafilter Index :=
  U.bind fun i => W.map (fun q => (i, q))

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}

theorem eventually_nested {F : Index → Prop} :
    (∀ᶠ p : Index in nested U W, F p) ↔ (∀ᶠ i in U, ∀ᶠ q in W, F (i, q)) :=
  Iff.rfl

theorem nested_le (U : Ultrafilter ℕ) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) :
    (nested U W : Filter Index) ≤ mesh U := by
  intro s hs
  apply eventually_nested.mpr
  exact (eventually_mesh.mp hs).mono fun _ hi =>
    Eventually.filter_mono hW (eventually_curry_iff.mpr hi)

/-- Taking the limit over the inner ultrafilter and then the outer ultrafilter
gives the limit along the nested ultrafilter. -/
theorem tendsto_nested {T : Type*} [TopologicalSpace T] {F : Index → T} {g : ℕ → T} {b : T}
    (hF : ∀ᶠ i in U, Tendsto (fun q : ℕ × ℕ => F (i, q)) W (𝓝 (g i)))
    (hg : Tendsto g U (𝓝 b)) :
    Tendsto F (nested U W) (𝓝 b) := by
  refine tendsto_nhds.mpr fun s hs hb => ?_
  apply eventually_nested.mpr
  filter_upwards [hF, hg.eventually (hs.mem_nhds hb)] with i hi hgi
  exact hi.eventually (hs.mem_nhds hgi)

variable {t : ℕ → ℝ} {P : Patch} {X : Ultra.operators Wave.Layer}

private theorem Framed.fixed_rows (hP : Framed (nested U W) t P) :
    ∃ B : ℕ → Finset Sweep.Site, ∀ᶠ p : Index in nested U W, P p.1 p.2.1 ⊆ B p.1 := by
  obtain ⟨C, _, hC⟩ := hP
  refine ⟨fun i => layer ⌈C * Real.exp (t i)⌉₊, ?_⟩
  filter_upwards [hC] with p hp x hx
  rw [layer, Fintype.mem_piFinset]
  intro j
  have hj := abs_le.mp ((hp x hx j).trans (Nat.le_ceil _))
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩

theorem Framed.row_subset (hP : Framed (nested U W) t P) :
    ∀ᶠ i in U, ∃ B : Finset Sweep.Site, ∀ᶠ q : ℕ × ℕ in W, P i q.1 ⊆ B := by
  obtain ⟨B, hB⟩ := hP.fixed_rows
  exact (eventually_nested.mp hB).mono fun i hi => ⟨B i, hi⟩

/-- A reading on a fixed finite support along the inner ultrafilter in row `i`. -/
def rowOn (W : Ultrafilter (ℕ × ℕ)) (X : Ultra.operators Wave.Layer)
    (i : ℕ) (B : Finset Sweep.Site) : Prop :=
  ∀ᶠ q : ℕ × ℕ in W, ∃ hs : block q.2 B ⊆ Patch.total (i, q),
    ∃ M : Matrix (UniqueCFT.Entropy.Pattern (block q.2 B))
      (UniqueCFT.Entropy.Pattern (block q.2 B)) ℂ,
      X.val (i, q) = Wave.onRegion hs M

theorem Framed.rowOn (hP : Framed (nested U W) t P)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (hX : Wave.On (nested U W) P X) :
    ∀ᶠ i in U, ∃ B : Finset Sweep.Site, rowOn W X i B := by
  obtain ⟨B, hB⟩ := hP.fixed_rows
  let Q : Patch := fun i _ => B i
  have hfit : ∀ᶠ p : Index in nested U W, Q.bits p ⊆ Patch.total p := by
    apply eventually_nested.mpr
    refine .of_forall fun i => Eventually.filter_mono hW (eventually_curry_iff.mpr ?_)
    filter_upwards [Equator.Plane.Limit.eventually_layer (B i)] with n hn
    exact .of_forall fun k => block_mono le_rfl hn
  have hQ : Wave.On (nested U W) Q X :=
    hX.mono (hB.mono fun _ hp => block_mono le_rfl hp) hfit
  exact (eventually_nested.mp hQ).mono fun i hi => ⟨B i, hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
