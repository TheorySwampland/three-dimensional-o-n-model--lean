module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Crop.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Crop

/-! # One selection of the marked labels for all heights -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling QFTInfra.Foundation Mesh
open Mesh.Root (Nets Trim)

variable {N : Nets} {b : Bool} {w : Nets.Sample} {n : ℕ} {h A M L d D c : ℝ}
    {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing} {x y : Point 2}
    {J : Type} {e : J ↪ Index N L} {i : J} {j : Index N L}
    {u : Test} {R : Local.Region u}

theorem U_crop (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window)
    (c : ℝ) (x y : Point 2) (s : Root.Ready R n A h)
    (hw : Root.phaseIn b w) (hℓ : N.length b = n*h) (hd : 0 ≤ d)
    (j : Index N ((d+4)/h))
    (hj : ‖(Root.markedTable N b w W ν z n h ((d+4)/h) c x y).pos j‖ ≤ d) :
    let M := depth A h
    let L := (d+4)/h
    let T := Root.markedTable N b w W ν z n h L c x y
    ∃ (e : Index N (2*M) ↪ Index N L) (i : Index N (2*M)), e i = j ∧
      (∀ a : Fin 2, e (.inr a) = .inr a) ∧
      (∀ a : Grid.Net.Index N.k (2*M), ∃ p, e (.inl a) = .inl p) ∧
      (∀ t, radius (T.pos t - T.pos j) ≤ 100 * (h*M) → t ∈ Set.range e) ∧
      Trim {T with root := j} (U e i T) e (100 * (h*M)) ∧
      ∀ η : Height.Label,
        let V := Root.markedTable N b (Nets.replaceHeight b w η) W ν z n h L c x y
        Trim {V with root := j} (U e i V) e (100 * (h*M)) := by
  obtain ⟨e,i,hi,hr,hl,hc⟩ := crop ν z W c x y s hw hℓ hd j hj
  exact ⟨e,i,hi,hr,hl,hc,U_trim hi hc,U_refresh_trim hi hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
