module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Infinity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Frame

/-!
# The magnetic word in the normalized two-point chart

The unit-separated insertions are kept fixed. All changes of coordinates
are on the magnetic letters. The local and remote estimates in this
file are in their original physical coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Motion

variable {m : ℕ} {z : Fin m → Space} {p : Space} {δ q : ℝ}
    {F : (Fin m → Space) → ℝ} {f : Space → ℝ}

/-- The annular bound uses distances in the original word. The clustering
bound tests one point whose preimage is separated from the two insertions. -/
structure Travel (p : Space) (δ : ℝ) (F : (Fin m → Space) → ℝ) (z : Fin m → Space)
    (q : ℝ) : Prop where
  packed : Packed p δ F
  scale : ∀ t s, 0 < s → (∀ i, 1 < ‖moved z t s i‖) →
    HasDerivAt (fun r => (r^δ)^m * pull p δ F (moved z t r)) 0 s
  cluster : ∃ w : Space, 1 < ‖w‖ ∧ ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
    |(s^δ)^m * pull p δ F (fun i => w + s • z i) - q| ≤ C * Real.sqrt s

def Travel.remote (h : Travel p δ F z q) (hp : ‖p‖ = 1) (hd : 0 ≤ δ)
    (hz : Function.Injective z) (he : ∀ t, f t = pull p δ F (fun i => z i+t)) :
    Remote δ f q where
  m := m
  z := z
  injective := hz
  R := 1
  radius := zero_le_one
  word := pull p δ F
  initial t _ := he t
  dilation := h.scale
  annulus _ hc := h.packed.annulus hp hd hc
  cluster := h.cluster

theorem Admissible.extend_weighted (hz : Admissible p z) (hp : p ≠ 0)
    {G : (Fin m → Space) → ℝ} (hc : ContinuousAt G z)
    (he : ∀ y, Admissible p y → Generic p y → weights p δ y * G y = 0) : G z = 0 :=
  hz.extend hp hc fun y hy hg => (mul_eq_zero.mp (he y hy hg)).resolve_left
    (weights_pos hy.pole _).ne'

open scoped Classical in
def exceptions (p : Space) (z : Fin m → Space) : Finset Space :=
  Finset.univ.image (fun i => -z i) ∪ Finset.univ.image (fun i => -p-z i)

theorem Admissible.zero_regular (hz : Admissible p z) : 0 ∉ exceptions p z := by
  classical
  rw [exceptions,Finset.mem_union,Finset.mem_image,Finset.mem_image]
  rintro (⟨i,_,hi⟩|⟨i,_,hi⟩)
  · exact hz.first i (neg_eq_zero.mp hi)
  exact hz.pole i (sub_eq_zero.mp hi).symm

open Grading

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
    {A : Grading.Action W} {R : Grading.Action V} {B : Form V}
    {d : ℝ} {j : ℕ} {w : W}

/-- A physical pair measurement in the orientation of the lattice mirror.
The upper and lower insertions have fixed positions zero and e₂. -/
structure Trial (A : Grading.Action W) (R : Grading.Action V) (B : Form V)
    (w : W) (d δ : ℝ) (F : (Fin m → Space) → ℝ) (z : Fin m → Space) (q : ℝ) where
  G : Space → W →ₗ[ℝ] ℝ
  initial : ∀ t, G t w = response (basis 2) δ F z t
  smooth : ∀ t ∉ exceptions (basis 2) z, ContDiffAt ℝ 2 (response (basis 2) δ F z) t
  ward : ∀ t ∉ exceptions (basis 2) z, ∀ (i : Fin 3) (v : W),
    HasDerivAt (fun r : ℝ => G (t + r • basis i) v) (-G t (velocity A i v)) 0
  tests : ∀ i, Multipole.Tests A R B w d δ (fun x => response (basis 2) δ F z (-z i+x))
  bounds : EndBounds (basis 2) δ F z
  travel : Travel (basis 2) δ F z q

def Trial.experiment (e : Trial A R B w d δ F z q)
    (h : A.Law) (hn : Shift.Nil (A.K 2)) (hp : A.Primary d w)
    (hz : Admissible (basis 2) z) (hg : Generic (basis 2) z) (hd : 0 ≤ δ) :
    Experiment A R B w d δ := by
  let H := fun t => (e.G t).comp (frame hn)
  have he : (fun t => H t w) = response (basis 2) δ F z := by
    funext t
    rw [show H t w = e.G t (frame hn w) from rfl,frame_primary hn hp,e.initial]
  refine ⟨_,hz.zero_regular,H,?_,velocity_ward h hn e.ward,?_,q,
    e.travel.remote (basis_unit 2) hd hz.injective (congrFun he)⟩
  · intro t ht
    rw [he]
    exact e.smooth t ht
  intro a ha
  rw [he]
  classical
  rw [exceptions,Finset.mem_union,Finset.mem_image,Finset.mem_image] at ha
  rcases ha with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · exact Or.inr ⟨e.bounds.first (basis_unit 2) hg i,e.tests i⟩
  exact Or.inl (e.bounds.second hz.injective i)

theorem Trial.value (e : Trial A R B w d δ F z q)
    (h : A.Law) (hn : Shift.Nil (A.K 2)) (hp : A.Primary d w)
    (hz : Admissible (basis 2) z) (hg : Generic (basis 2) z)
    (hf : Floor R) (hb : R.Radial B) (hr : R.Law) (hδ : 1/2 < δ) (hδ' : δ < 1)
    (he : Endpoint j d) (hs : A.Spin j w) (hl : A.laplace w = 0) :
    weights (basis 2) δ z * F (fromChart (basis 2) ∘ z) = q := by
  have hu := (e.experiment h hn hp hz hg (by linarith)).constant hf hb hr hδ hδ' he hs hl
  change e.G 0 (frame hn w) = q at hu
  have hz' : translated z 0 = z := funext fun _ => add_zero _
  rwa [frame_primary hn hp,e.initial,response,hz',pull] at hu

theorem word_eq {K : (Fin m → Space) → ℝ}
    (h : A.Law) (hn : Shift.Nil (A.K 2)) (hp : A.Primary d w)
    (hf : Floor R) (hb : R.Radial B) (hr : R.Law) (hδ : 1/2 < δ) (hδ' : δ < 1)
    (he : Endpoint j d) (hs : A.Spin j w) (hl : A.laplace w = 0)
    (hc : ContinuousAt (fun y => F (fromChart (basis 2) ∘ y) - K (fromChart (basis 2) ∘ y)) z)
    (hz : Admissible (basis 2) z)
    (ht : ∀ y, Admissible (basis 2) y → Generic (basis 2) y →
      Nonempty (Trial A R B w d δ F y (weights (basis 2) δ y * K (fromChart (basis 2) ∘ y)))) :
    F (fromChart (basis 2) ∘ z) = K (fromChart (basis 2) ∘ z) := by
  have hne : basis 2 ≠ 0 := norm_ne_zero_iff.mp (by rw [basis_unit]; exact one_ne_zero)
  refine sub_eq_zero.mp (hz.extend_weighted (δ := δ) hne hc ?_)
  intro y hy hgen
  obtain ⟨e⟩ := ht y hy hgen
  rw [mul_sub,e.value h hn hp hy hgen hf hb hr hδ hδ' he hs hl,sub_self]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
