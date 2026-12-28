module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Table

/-!
# The table retained by a fixed injection of labels

Restrict all observations and velocities along the same injection.
No row is re-sampled. Changing the root or refreshing heights does
not change how the short table reads the long one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical QFTInfra.Foundation Mesh
open Mesh.Root (Trim)

variable {I J : Type} {T : Grid.Table I} {ν : Grid.Law} {h a B D : ℝ}

def U (e : J ↪ I) (i : J) (T : Grid.Table I) : Grid.Table J where
  root := i
  pos := T.pos ∘ e
  signal j := T.signal (e j.1, j.2)
  velocity j := T.velocity (e j)

theorem U_trim {e : J ↪ I} {i : J} {j : I} (hi : e i = j)
    (hc : ∀ t, radius (T.pos t - T.pos j) ≤ D → t ∈ Set.range e) :
    Trim {T with root := j} (U e i T) e D :=
  ⟨hi.symm, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, hc⟩

theorem U_bounds (e : J ↪ I) (i : J) (ht : Probe.Bounds ν h a B T) :
    Probe.Bounds ν h a B (U e i T) :=
  ⟨fun j => ht.signal (e j.1, j.2), fun j d c => ht.velocity (e j) d c⟩

theorem U_inside (e : J ↪ I) (i : J) {b : Spacing} (ht : Support.Inside T b h) :
    Support.Inside (U e i T) b h :=
  ⟨fun j c => ht.signal (e j) c, fun j d c => ht.velocity (e j) d c⟩

theorem U_finite (e : J ↪ I) (i : J) (ht : Probe.FiniteMoment ν T) :
    Probe.FiniteMoment ν (U e i T) :=
  ⟨fun j => ht.signal (e j.1, j.2), fun j d c => ht.velocity (e j) d c⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
