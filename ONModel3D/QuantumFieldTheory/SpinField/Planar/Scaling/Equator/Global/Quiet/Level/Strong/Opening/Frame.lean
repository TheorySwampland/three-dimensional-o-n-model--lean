module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Pass
public import UniqueCFT.Entropy.Pulse.Charge

/-! Charge each displayed component to the part of the exterior
condition inside its own frame. All earlier components are already
outside the frame and so can be given to its remote observer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Set
open Refined.Cell (Seam)
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K b w h ε : ℝ} {D T A B : Set ℂ} {d φ : ℂ → ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

open UniqueCFT.Entropy.Isolated (planeNet_openLimit)

def frameCharge (x : H) (M : Set ℂ → VonNeumannAlgebra H) (X F Y : Set ℂ) :=
  chargeAt x (M (X ∩ F)) (join (M (X ∩ F)) (M F).commutant) (M Y)

variable {ι : Type*} {P X : Set ℂ} {F Y : ι → Set ℂ}

structure Frames (M : Set ℂ → VonNeumannAlgebra H) (P T : Set ℂ)
    (F Y : ι → Set ℂ) : Prop where
  opened : ∀ i, IsOpen (F i)
  rim : ∀ i, Seam M (frontier (F i))
  read : ∀ i, IsOpen (Y i)
  within : ∀ i, Y i ⊆ F i ∩ T
  remote : ∀ i, Disjoint P (F i)
  apart : ∀ i j, i ≠ j → Disjoint (Y j) (F i)

local notation "𝓜" => planeNet G.net

theorem separate_frame (m : Seamless 𝓜) (hx : IsOpen X)
    (ha : IsOpen A) (hs : Seam 𝓜 (frontier A)) :
    𝓜 X ≤ join (𝓜 (X ∩ A)) (𝓜 A).commutant := by
  rw [hs.unbounded m hx]
  have hg : X \ frontier A ⊆ (X ∩ A) ∪ exterior A := by
    intro z hz
    by_cases ho : z ∈ closure A
    · exact .inl ⟨hz.1,interior_subset (by_contra fun h => hz.2 ⟨ho,h⟩)⟩
    exact .inr ho
  refine (m.planar.isotone hg).trans ?_
  rw [union_net m (hx.inter ha) (exterior_open _)]
  exact join_mono le_rfl (m.planar.locality (Set.disjoint_left.mpr fun _ he h => he (subset_closure h)))

namespace Frames

def displayed (X : Set ℂ) (Y : ι → Set ℂ) (l : Finset ι) :=
  X ∪ ⋃ i ∈ l, Y i

theorem opened_display (p : Frames M P T F Y) (hx : IsOpen X) (l : Finset ι) :
    IsOpen (displayed X Y l) :=
  hx.union (isOpen_iUnion fun i => isOpen_iUnion fun _ => p.read i)

theorem disjoint_display (p : Frames M P T F Y) (hx : Disjoint X P) (l : Finset ι) :
    Disjoint (displayed X Y l) P := by
  refine Disjoint.union_left hx (Set.disjoint_iUnion_left.mpr fun i =>
    Set.disjoint_iUnion_left.mpr fun _ => ?_)
  exact (p.remote i).symm.mono_left ((p.within i).trans inter_subset_left)

theorem remote_display (p : Frames 𝓜 P T F Y) (m : Seamless 𝓜) (hx : IsOpen X)
    {i : ι} {l : Finset ι} (hi : i ∉ l) :
    join (𝓜 (displayed X Y l)) (𝓜 P) ≤ join (𝓜 (X ∩ F i)) (𝓜 (F i)).commutant := by
  have he : Disjoint (⋃ j ∈ l, Y j) (F i) :=
    Set.disjoint_iUnion_left.mpr fun j => Set.disjoint_iUnion_left.mpr fun hj =>
      p.apart i j (fun h => hi (h.symm ▸ hj))
  have ho : IsOpen (⋃ j ∈ l, Y j) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => p.read j
  rw [displayed,union_net m hx ho]
  exact join_le.mpr ⟨join_le.mpr ⟨separate_frame m hx (p.opened i) (p.rim i),
    (m.planar.locality he).trans (le_join_right _ _)⟩,
    (m.planar.locality (p.remote i)).trans (le_join_right _ _)⟩

theorem charge [TopologicalSpace.SeparableSpace H] (p : Frames 𝓜 P T F Y)
    (m : Seamless 𝓜) (v : Vacuum x) (hp : IsOpen P) (hP : P ⊆ T) (l : Finset ι) :
    chargeAt x (𝓜 (exterior T)) (𝓜 (displayed (exterior T) Y l)) (𝓜 P) ≤
      ∑ i ∈ l, frameCharge x 𝓜 (exterior T) (F i) (Y i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp [displayed,chargeAt_self]
  | @insert i l hi ih =>
    let X := exterior T
    let R := displayed X Y l
    have hm := m.planar
    have hx : IsOpen X := exterior_open _
    have hd : Disjoint X T := Set.disjoint_left.mpr fun _ h h' => h (subset_closure h')
    have ho : IsOpen R := p.opened_display hx l
    have hs := hm.locality (p.disjoint_display (hd.mono_right hP) (insert i l))
    have hr := hm.locality (p.disjoint_display (hd.mono_right hP) l)
    have hi' : displayed X Y (insert i l) = R ∪ Y i := by
      ext z
      simp [R,displayed,or_left_comm,or_comm]
    have h₁ : 𝓜 X ≤ 𝓜 R := hm.isotone subset_union_left
    have h₂ : 𝓜 R ≤ 𝓜 (displayed X Y (insert i l)) := hm.isotone
      (show R ⊆ displayed X Y (insert i l) by rw [hi']; exact subset_union_left)
    have hp' := open_matrix hm (planeNet_openLimit G.net) hp
    have hn : 𝓜 (X ∩ F i) ≤ 𝓜 R := (hm.isotone inter_subset_left).trans h₁
    have hc := hm.locality (Disjoint.mono
      (show X ∩ F i ⊆ X from inter_subset_left) ((p.within i).trans inter_subset_right) hd)
    have he : Apart (𝓜 (F i)).commutant (𝓜 (Y i)) :=
      anti (hm.isotone ((p.within i).trans inter_subset_left))
    rw [chain v hp' h₁ h₂ hs,hi',union_net m ho (p.read i),Finset.sum_insert hi,add_comm
      (frameCharge ..)]
    exact add_le_add ih (endpoint v hp'
      (open_matrix hm (planeNet_openLimit G.net) (p.read i)) hr hn
      (p.remote_display m hx hi) (hc.join_left he))

end Frames

theorem Slit.ends [TopologicalSpace.SeparableSpace H] [Fintype ι]
    (s : Slit 𝓜 D T φ d K b w h)
    (m : Seamless 𝓜) (v : Vacuum x) (g : Vacuum G.vacuum) (he : Estimates x 𝓜 K b ε)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hε : 0 ≤ ε) (ha : A ⊆ east (T \ closure D) φ w) (hb : B ⊆ west (T \ closure D) φ w)
    (p : Frames 𝓜 (T \ closure D) T F Y)
    (hy : ∀ z ∈ T, |φ z| ≤ h → d z ≤ 8*b → ∃ i, z ∈ Y i) :
    chargeAt x (𝓜 D) (join (𝓜 D) (𝓜 A)) (𝓜 B) ≤ ENNReal.ofReal (3*ε) +
      ∑ i, frameCharge x 𝓜 (exterior T) (F i) (Y i) := by
  let C := exterior (unread d (fun z => |φ z|) b w h)
  let R := Frames.displayed (exterior T) Y Finset.univ
  have hC : 𝓜 C ≤ 𝓜 R := by
    rw [s.rim.unbounded m (show IsOpen C from exterior_open _)]
    refine m.planar.isotone fun z hz => ?_
    by_cases hT : z ∈ closure T
    · have ht : z ∈ T := interior_subset (by_contra fun h => hz.2 ⟨hT,h⟩)
      have hh : 0 < d z := by rwa [s.depth] at ht
      obtain ⟨hl,hd⟩ := read_bounds hz.1 hh
      obtain ⟨i,hi⟩ := hy z ht hl hd
      exact .inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ i,hi⟩⟩)
    exact .inl hT
  have hP : Disjoint (exterior T) (T \ closure D) :=
    Set.disjoint_left.mpr fun _ h h' => h (subset_closure h'.1)
  exact (s.charge m v g he hc hε ha hb).trans (add_le_add le_rfl
    ((chargeAt_le_of_interval v.unit le_rfl hC (m.planar.locality hP)
      (m.planar.locality (p.disjoint_display hP Finset.univ))).trans
      (p.charge m v s.opened_arms sdiff_subset Finset.univ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
end
