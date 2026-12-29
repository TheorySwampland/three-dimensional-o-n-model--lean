module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Series

/-! A radial gap of fixed positive relative width separates a
polynomially growing near reading from a remote reading. The output
window and the outer support box can grow by any further amount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Insertion.Geometry (near far ordered grows)
open Recovery.Layer.Band.Tree (combine)

def innerBox (r : ℕ) (i : Fin (k+1)) (n : ℕ) := box (combine (near i n) r)
def middleBox (i : Fin (k+1)) (n : ℕ) := box (far i n)
def Fits (i : Fin (k+1)) (S : ℕ → Finset Site) : Prop :=
  ∀ᶠ n in atTop, ∃ j, S n = box j ∧ far i n ≤ j

def Away (i : Fin (k+1)) (g : ℕ → regular hk) : Prop :=
  ∀ᶠ n in atTop, ∃ N : ℕ, Supported (box N \ box (combine (far i n) r)) (g n)

def Inside (V : ℕ → Finset Site) (f : ℕ → regular hk) : Prop :=
  ∀ᶠ n in atTop, Supported (V n) (f n)

variable {S : ℕ → Finset Site} {i : Fin (k+1)}
    {f g : ℕ → regular hk} {V : ℕ → Finset Site}

theorem Inside.times (hf : Inside V f) (hg : Inside V g) : Inside V (productSeq f g) :=
  (hf.and hg).mono fun _ hu => hu.1.times hu.2

theorem Screen.factor (he : Screen e) (hv : Fits i S)
    (hf : Moderate f) (hg : Moderate g)
    (hi : Inside (innerBox r i) f) (ho : Away i g) :
    Close (observe e S (productSeq f g))
      (productSeq (observe e (middleBox i) f) (observe e S g)) := by
  obtain ⟨C,c,hC,hc,h⟩ := he
  refine small_of_gap i hC hc hf hg (((hf.product hg).observe e S).sub
    ((hf.observe e (middleBox i)).product (hg.observe e S))) ?_
  filter_upwards [hv,hi,ho,(grows k).eventually (eventually_ge_atTop 17)] with n hn h₁ h₂ h₃
  obtain ⟨j,hj,hj'⟩ := hn
  obtain ⟨N,hN⟩ := h₂
  have hbox : N ≤ combine (max j N) r :=
    (le_max_right _ _).trans (Tree.le_combine _ _)
  have h₂ := hN.mono (Finset.sdiff_subset_sdiff (Critical.Cut.box_subset hbox)
    (Finset.Subset.refl _))
  obtain ⟨ha,hb,_⟩ := ordered i n
  have hu : (far i n:ℝ) - near i n = Geometry.scale k n := by
    rw [← hb,Nat.cast_add,add_sub_cancel_left]
  have hm := h (l := near i n) (n := far i n) (by omega) (by omega) hj'
    (le_max_left j N) (f n) (g n) h₁ h₂
  rw [hu] at hm
  simp only [Pi.sub_apply,observe,productSeq,hj,middleBox]
  exact hm

theorem Screen.swap (he : Screen e) (hv : Fits i S)
    (hf : Moderate f) (hg : Moderate g)
    (hi : Inside (innerBox r i) f) (ho : Away i g) :
    Close (observe e S (productSeq f g))
      (productSeq (observe e S g) (observe e (middleBox i) f)) := by
  have h := he.factor hv hf hg hi ho
  rwa [show productSeq (observe e S g) (observe e (middleBox i) f) =
    productSeq (observe e (middleBox i) f) (observe e S g) from funext fun _ => times_comm ..]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
