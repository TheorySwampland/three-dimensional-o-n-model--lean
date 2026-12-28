module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Crop.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Crop.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Regime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Table

/-! # The selected table with uniform physical motion rows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling QFTInfra.Foundation Mesh
open Mesh.Root (Nets Trim)

variable {N : Nets} {b : Bool} {w : Nets.Sample} {n : ℕ} {h A M L d D c : ℝ}
    {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing} {x y : Point 2}
    {J : Type} {e : J ↪ Index N L} {i : J} {j : Index N L}
    {u : Test} {R : Local.Region u}

open Posterior (momentCost)

variable {a B E : ℝ} {P : ℕ}

/-- The label map is fixed once, before refreshing the independent
height random variable. Both the trim and the weighted test hold for
each realization of that variable. -/
theorem U_crop_weighted (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window)
    (x y : Point 2) (s : Root.Ready R n A h)
    (hw : Root.phaseIn b w) (hℓ : N.length b = n*h) (hd : 0 < d)
    (j : Index N ((d+4)/h))
    (hj : ‖(Root.markedTable N b w W ν z n h ((d+4)/h) (h^4) x y).pos j‖ ≤ d)
    (hav : Mesh.Chain.Marked.Available ν W z N.k A a B d u n h E P)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (ha : 0 < a) (hB : 1 ≤ B)
    (ht : ∀ η, Probe.Bounds ν h a B
      (Root.markedTable N b (Nets.replaceHeight b w η) W ν z n h ((d+4)/h) (h^4) x y)) :
    let M := depth A h
    let L := (d+4)/h
    let T := Root.markedTable N b w W ν z n h L (h^4) x y
    ∃ (e : Index N (2*M) ↪ Index N L) (i : Index N (2*M)), e i = j ∧
      (∀ a : Fin 2, e (.inr a) = .inr a) ∧
      (∀ a : Grid.Net.Index N.k (2*M), ∃ p, e (.inl a) = .inl p) ∧
      (∀ t, radius (T.pos t - T.pos j) ≤ 100 * (h*M) → t ∈ Set.range e) ∧
      Trim {T with root := j} (U e i T) e (100 * (h*M)) ∧
      ∀ η : Height.Label,
        let V := Root.markedTable N b (Nets.replaceHeight b w η) W ν z n h L (h^4) x y
        Trim {V with root := j} (U e i V) e (100 * (h*M)) ∧
        ∀ m : ℝ, |m| ≤ momentCost a B 2 →
          Probe.Weighted ν V (U e i V) e m
            (Probe.motionWeight a B * (Price.count N.k d * h⁻¹^3)^2 * Real.exp (-(M^2/4))) := by
  obtain ⟨e,i,hi,hr,hl,hc,htrim,href⟩ := U_crop ν z W (h^4) x y s hw hℓ hd.le j hj
  refine ⟨e,i,hi,hr,hl,hc,htrim,fun η => ⟨href η,?_⟩⟩
  intro m hm
  have hw' : Root.phaseIn b (Nets.replaceHeight b w η) := by
    cases b <;> exact hw
  have hp := hav.positioned N b _ hℓ hw' x hx y hy
  have ht' := hav.setting.weighted hℓ hp (ht η) (href η) ha hB
    hav.rate hav.budget hav.dimension hav.motion m
  exact ht'.mono (crop_price N.hk s.spacing hav.setting.small hd ha hB hm
    (zero_le_one.trans s.depth) hav.depth_le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
