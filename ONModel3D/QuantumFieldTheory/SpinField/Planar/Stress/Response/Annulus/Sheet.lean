module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Replace

/-! Subtables of the ordinary net plus two external probes. The same
layout description covers the full table, a recentered physical crop,
and a subtable that includes only one of the extra reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh
open Mesh.Root (Nets)
open Mesh.Root.Block
open NonGaussian StatisticalMechanics.PhaseDiagram
open Height.Distance (Profile)
open scoped Classical


abbrev Index (N : Nets) (L : ℝ) := Grid.Net.Index N.k L ⊕ Fin 2

variable {I : Type} [Fintype I] {N : Nets} {L : ℝ}

def ordinary (e : I ↪ Index N L) : Finset I :=
  Finset.univ.filter fun i => ∃ j, e i = .inl j

theorem mem_ordinary (e : I ↪ Index N L) (i : I) :
    i ∈ ordinary e ↔ ∃ j, e i = .inl j := by simp only [ordinary, Finset.mem_filter,
      Finset.mem_univ, true_and]

def label (b : Bool) (e : I ↪ Index N L) (i : I) : Nets.Label :=
  (b, Sum.elim (fun j : Grid.Net.Index N.k L => j.val) (fun _ => 0) (e i))

omit [Fintype I] in
theorem label_inl (b : Bool) (e : I ↪ Index N L) {i : I} {j : Grid.Net.Index N.k L}
    (he : e i = .inl j) : label b e i = (b,j.val) := by
  rw [label, he]
  rfl

theorem distinct (b : Bool) (e : I ↪ Index N L) :
    Set.InjOn (label b e) (ordinary e : Set I) := by
  intro i hi j hj he
  obtain ⟨k,hk⟩ := (mem_ordinary e i).mp hi
  obtain ⟨l,hl⟩ := (mem_ordinary e j).mp hj
  rw [label_inl b e hk, label_inl b e hl] at he
  exact e.injective (hk.trans ((congrArg Sum.inl
    (show k = l from Subtype.ext (congrArg Prod.snd he))).trans hl.symm))

theorem extra_index (e : I ↪ Index N L) {i : I} (hi : i ∉ ordinary e) :
    ∃ j, e i = .inr j := by
  rcases he : e i with j|j
  · exact (hi ((mem_ordinary e i).mpr ⟨j,he⟩)).elim
  · exact ⟨j,rfl⟩

theorem few (e : I ↪ Index N L) : Fintype.card I ≤ (ordinary e).card + 2 := by
  let g (i : I) := Sum.elim (fun _ => 0) id (e i)
  have he (i : I) (hi : i ∈ (ordinary e)ᶜ) : e i = .inr (g i) := by
    obtain ⟨j,hj⟩ := extra_index e (Finset.mem_compl.mp hi)
    simp only [g, hj, Sum.elim_inr, id_eq]
  have hc : ((ordinary e)ᶜ).card ≤ (Finset.univ : Finset (Fin 2)).card := by
    refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
    exact fun i hi j hj hij =>
      e.injective ((he i hi).trans ((congrArg Sum.inr hij).trans (he j hj).symm))
  rw [Finset.card_compl, Finset.card_univ, Fintype.card_fin] at hc
  omega

def sheet (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (w : Nets.Sample)
    (b : Bool) (e : I ↪ Index N L) (T : Grid.Table (Index N L))
    (x : Profile) (j : I × Fin 2) : Observable :=
  if j.1 ∈ ordinary e then Mesh.Root.Block.kept N W ν r w b (label b e) (ordinary e) x j
  else T.signal (e j.1,j.2)

theorem measurable_sheet (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (w : Nets.Sample)
    (b : Bool) (e : I ↪ Index N L) {T : Grid.Table (Index N L)}
    (ht : ∀ j, Measurable (T.signal j)) (j : I × Fin 2) :
    Measurable fun p : Profile × SpinConfiguration 2 => sheet N W ν r w b e T p.1 j p.2 := by
  by_cases h : j.1 ∈ ordinary e
  · simp only [sheet, ite_eq_left h]
    exact Mesh.Root.Block.measurable_kept N W ν r w b (label b e) (ordinary e) j
  · simp only [sheet, ite_eq_right h]
    exact (ht _).comp measurable_snd

/-- Every ordinary report fits in one common finite spin box. -/
def Room (N : Nets) (b : Bool) (w : Nets.Sample) (L : ℝ) (r : ℕ) : Prop :=
  ∀ j : Grid.Net.Index N.k L, Root.extent (N.length b) (N.point w (b,j.val)) ≤ r

theorem channel_full (W : Grid.Window) (ν : Grid.Law)
    {p : Point 2} {k ℓ : ℝ} {r : ℕ} (hk : 4 ≤ k) (hℓ : 4 ≤ ℓ)
    (hr : Root.extent ℓ p ≤ r) (g : SpinGroup 3) (v : ℝ)
    (a : Option Posterior.Axis) (c : Fin 2) :
    W.channel ν r k ℓ g v p a c = W.channel ν (Root.extent ℓ p) k ℓ g v p a c := by
  funext σ
  have hu := Root.extent_covers W ν hk hℓ g v p a
  have hw (i) (hi : W.weight ν k ℓ g v p a i ≠ 0) : i ∈ box r :=
    Cut.box_subset hr (hu i hi)
  rw [W.channel_eq_tsum hw, W.channel_eq_tsum hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
