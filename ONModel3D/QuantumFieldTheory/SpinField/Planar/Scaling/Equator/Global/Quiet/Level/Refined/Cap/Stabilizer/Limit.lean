module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Reading

/-! The alternative meshes have the same limit for the original vector and its image, at a single admissible dyadic phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric Filter
open Refined.Cell (envelope)
open Refined.Dyadic (step)
open Refined.Congruence (Transport Scene Pencil Ruler)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x y : H} {φ ψ : ℂ → ℂ} {F F' : Pencil} {A E : Set ℂ}
    {u t d b δ i o : ℝ} {U : Motion H} {c : ℂ}
    [TopologicalSpace.SeparableSpace H]

local notation "P" => placed (planeNet G.net) t

theorem equal (h : Scene G x t u) (h' : Scene G y t u)
    (he : Cap.Window u E) (hd : d ∈ Ioo (1:ℝ) 2) (ha : Select.Aligned u d E)
    {η : ℕ → ℝ} (ht : Tendsto η atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∃ v w, Surface.Sample P x G.vacuum u (step d n) E v ∧
        Surface.Sample P y G.vacuum u (step d n) E w ∧ |v-w| ≤ η n) :
    Surface.one P x G.vacuum u (step d) E = Surface.one P y G.vacuum u (step d) E := by
  let good (n : ℕ) (v w : ℝ) := Surface.Sample P x G.vacuum u (step d n) E v ∧
      Surface.Sample P y G.vacuum u (step d n) E w ∧ |v-w| ≤ η n
  have hp (n : ℕ) : ∃ v w, (∃ a b, good n a b) → good n v w := by
    by_cases hm : ∃ a b, good n a b
    · obtain ⟨a,b,hv⟩ := hm
      exact ⟨a,b,fun _ => hv⟩
    exact ⟨0,0,fun h => (hm h).elim⟩
  choose v w hw using hp
  have hv : ∀ᶠ n in atTop, good n (v n) (w n) := hb.mono fun n hn => hw n hn
  have h₁ := h.converge hd he ha (v := v) (hv.mono fun _ h => h.1)
  have h₂ := h'.converge hd he ha (v := w) (hv.mono fun _ h => h.2.1)
  have hz : Tendsto (fun n => |v n-w n|) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => abs_nonneg _) (hv.mono fun _ h => h.2.2) ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂).abs hz))

theorem one (h : Scene G x t u) (hP : Pair P u c b δ i o)
    (hd : d ∈ Ioo (1:ℝ) 2) (ha : Select.Aligned u d (ball c b)) :
    Window.innerForm P G.vacuum u (step d) c b i o x =
      Surface.one P x G.vacuum u (step d) (ball c b) := by
  obtain ⟨K,hK,hk⟩ := ha
  have ht := zero_lt_one.trans hd.1
  have hl := Window.readings h.state h.vacuum h.unit h.ordinary hP (Dyadic.tends ht)
    (Dyadic.budget h.decay ht h.ratio hK hk)
  rw [Window.innerForm,Window.form,Window.mass_unit h.unit]
  exact hl.1.symm

theorem invariant (h : Scene G x t u) (h' : Scene G (U x) t u)
    (m : Transport P G.vacuum G.vacuum φ A U)
    (e : Domain P x G.vacuum u A (ball c b))
    (e' : Domain P (U x) G.vacuum u (φ '' A) (φ '' ball c b))
    (g : Ruler (envelope u) (ψ ∘ φ) F) (g' : Ruler (envelope u) ψ F')
    (hE : φ '' ball c b = ball c b) (hA : closure (ball c b) ⊆ A)
    (hP : Pair P u c b δ i o) (hd : d ∈ Ioo (1:ℝ) 2)
    (ha : Select.Aligned u d (ball c b)) :
    Window.innerForm P G.vacuum u (step d) c b i o (U x) =
      Window.innerForm P G.vacuum u (step d) c b i o x := by
  obtain ⟨η,ht,hb⟩ := compare h h' m e e' g g' hE hA hd ha
  rw [one h' hP hd ha,one h hP hd ha]
  exact (equal h h' e.target hd ha ht hb).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
