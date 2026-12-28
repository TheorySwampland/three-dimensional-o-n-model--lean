module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Match

/-! The label map from a local crop to the ordinary part of the full
table. The two additional probe labels are outside its range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Scaling


variable {N : Nets} {b : Bool} {w : Nets.Sample} {a i : Site}
    {k n : ℕ} {h M L : ℝ}

/-- The translated hundred-width crop is contained in a larger table. -/
def Contains (k : ℕ) (M L : ℝ) (i : Site) : Prop :=
  ∀ j : Grid.Net.Index k M, i + j.val ∈ Grid.Net.cells k L

namespace Contains

def index (f : Contains k M L i) : Grid.Net.Index k L :=
  ⟨i, by simpa only [Grid.Net.origin, add_zero] using f (Grid.Net.origin k M)⟩

def labels (f : Contains k M L i) : Grid.Net.Index k M ↪ Grid.Net.Index k L ⊕ Fin 2 where
  toFun j := .inl ⟨i + j.val, f j⟩
  inj' := by
    intro j t he
    exact Subtype.ext (add_left_cancel (congrArg Subtype.val (Sum.inl.inj he)))

theorem labels_origin (f : Contains k M L i) :
    f.labels (Grid.Net.origin k M) = .inl f.index :=
  congrArg Sum.inl (Subtype.ext (add_zero i))

theorem avoids (f : Contains k M L i) (j : Grid.Net.Index k M) (t : Fin 2) :
    f.labels j ≠ .inr t := fun he => Sum.inl_ne_inr he

end Contains

theorem length_physical (hn : 0 < n) (hℓ : N.length b = n*h) :
    (mesh n).val * N.length b = h := by
  rw [mesh_val hn, hℓ, inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

theorem point_difference (N : Nets) (b : Bool) (w : Nets.Sample) (i j : Site) :
    N.point w (b,j) - N.point w (b,i) =
      N.length b • Grid.turn w.1 (Grid.Net.relative N.k (j-i)) := by
  have he := N.point_localTag w (b,i) (j-i)
  change N.point w (b,i+(j-i)) - N.point w (b,i) = _ at he
  rwa [show i + (j-i) = j by abel] at he

theorem Contains.near (f : Contains N.k M L i)
    (hn : 0 < n) (hh : 0 < h) (hℓ : N.length b = n*h) (hM : 1 ≤ M)
    (j : Grid.Net.Index N.k L)
    (hd : radius ((mesh n).val • N.point w (b,j.val) -
      (mesh n).val • N.point w (b,i)) ≤ 100 * (h*M)) :
    Sum.inl j ∈ Set.range f.labels := by
  rw [← smul_sub, point_difference, smul_smul, length_physical hn hℓ,
    Geometry.radius_smul hh.le, mul_left_comm, mul_le_mul_iff_right₀ hh] at hd
  have hm := (Grid.Net.radial (by linarith [N.hk] : 1 ≤ (N.k:ℝ)) hM (j.val-i) w.1).mpr hd
  exact ⟨⟨j.val-i, hm⟩, congrArg Sum.inl (Subtype.ext (show i + (j.val-i) = j.val by abel))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
