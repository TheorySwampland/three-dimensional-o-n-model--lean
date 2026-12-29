module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Derivative.Ray

/-! Equivariance of a signed perturbation passes to the
derivative by permutation of the entire polynomial in its amplitude.
No positivity or boundedness of the perturbation enters this identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open Reference Meet MeasureTheory Filter Stress Critical
open Meet.Restart.Tagged
open Recovery.Letter.Restart.Symmetry
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A}
    {φ : Group3 →* Equiv.Perm A} {U : Reader A}

variable {μ : FieldLaw 2} {Δ : ℝ} {W : Reader A} {V : Field 2 → A → ℝ}

def Cell (K : Channel (width m) A) : Prop :=
  ∀ u : Space, ∀ i, i ∈ K.cell ↔ site u i ∈ K.cell

theorem Cell.of_erase (he : K.cell = (box m).erase 0) : Cell K := by
  intro u i
  have hi : site u i = 0 ↔ i = 0 := by
    exact (show site u i = 0 ↔ site u i = site u 0 by rw [Omit.site_zero]).trans
      (site u).injective.eq_iff
  rw [he,Finset.mem_erase,Finset.mem_erase]
  exact and_congr (not_congr hi.symm) (site_box u m i)

def Cell.perm (hc : Cell K) (u : Space) : Equiv.Perm ↥K.cell :=
  (site u).subtypeEquiv (hc u)

theorem Compatible.pattern (hk : Compatible φ K) (hc : Cell K) (g : Group3)
    (x : ↥K.cell → A) (a : A) :
    (K.rule ((φ g).symm ∘ x ∘ hc.perm g.1)).mass ((φ g).symm a) = (K.rule x).mass a := by
  let y (j : Site) := if h : j ∈ K.cell then x ⟨j,h⟩ else a
  have hy (d : ↥K.cell) : y d.val = x d := dite_eq_left d.property
  have hl : K.input (Restart.Layer.relabel (site g.1) (φ g) y) 0 =
      (φ g).symm ∘ x ∘ hc.perm g.1 := by
    funext d
    change (φ g).symm (y (site g.1 (width m • (0:Site) + d.val))) = _
    rw [smul_zero,zero_add]
    exact congrArg (φ g).symm (hy (hc.perm g.1 d))
  have hr : K.input y (site g.1 0) = x := by
    funext d
    change y (width m • site g.1 0 + d.val) = _
    rw [Omit.site_zero,smul_zero,zero_add]
    exact hy d
  have hh := hk g y 0 a
  rwa [hl,hr] at hh

def Direction (φ : Group3 →* Equiv.Perm A) (μ : FieldLaw 2) (V : Field 2 → A → ℝ) : Prop :=
  ∀ᵐ ω ∂μ.toMeasure, ∀ g a, V (Omit.transform g ω) ((φ g).symm a) = V ω a

theorem child_transform (Δ : ℝ) (m : ℕ) (g : Group3) (ω : Field 2) (i : Site) :
    child Δ m (Omit.transform g ω) i = Omit.transform g (child Δ m ω (site g.1 i)) := by
  rw [child,dilate,child,commute]

theorem Direction.ray_eq (hv : Direction φ μ V) (hw : Almost φ μ W)
    (hμ : ConformalLaw μ Δ) (hk : Compatible φ K) (hc : Cell K) :
    ∀ᵐ ω ∂μ.toMeasure, ∀ g b,
      ray Δ K W V (Omit.transform g ω) ((φ g).symm b) = ray Δ K W V ω b := by
  have hp (i : Site) : MeasurePreserving (fun ω => child Δ m ω i) μ.toMeasure μ.toMeasure :=
    (Restart.preserving hμ i).comp (Sensor.preserving hμ m)
  filter_upwards [(Sensor.preserving hμ m).quasiMeasurePreserving.ae hw,
    ae_all_iff.mpr (fun i => (hp i).quasiMeasurePreserving.ae hv)] with ω hw' hv'
  intro g b
  funext t
  let e := hc.perm g.1
  let E := e.symm.arrowCongr (φ g).symm
  symm
  refine Fintype.sum_equiv E _ _ fun x => ?_
  refine congrArg₂ (· * ·) ?_ (hk.pattern hc g x b).symm
  symm
  refine Fintype.prod_equiv e _ _ fun j => ?_
  apply congrArg₂ (· + ·)
  · rw [child,dilate]
    exact hw' g j.val (x (e j))
  rw [child_transform]
  exact congrArg (t * ·) (hv' (site g.1 j.val) g (x (e j)))

theorem Direction.update (hv : Direction φ μ V) (hw : Almost φ μ W)
    (hμ : ConformalLaw μ Δ) (hk : Compatible φ K) (hc : Cell K) :
    Direction φ μ (G Δ K W V) := by
  filter_upwards [hv.ray_eq hw hμ hk hc] with ω hω
  intro g b
  have hd := derivative Δ K W V (Omit.transform g ω) ((φ g).symm b)
  rw [hω g b] at hd
  exact hd.unique (derivative Δ K W V ω b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
