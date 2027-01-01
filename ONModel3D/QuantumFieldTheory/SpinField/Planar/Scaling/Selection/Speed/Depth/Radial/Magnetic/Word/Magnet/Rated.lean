module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Distance

/-! One family of rates suffices for the whole common menu of rounded positions and marked distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical Reference Filter Real
open Survey (Index extentBox axis span shell thickness core)
open Contact (Parcel)
open Magnetic.Word.Cross (gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g H j D N L k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark} {q : Spacing}
local notation "H₀" => thickness 4 j
local notation "B₀" => extentBox m j

open Selection.Observation.Estimate
variable {α c κ B : ℝ} {d : ℕ}

def rangeFactor (m g : ℕ) := ((8 * width m * g : ℕ):ℝ)+1

structure Rated (m g j l d : ℕ) (α c B κ : ℝ) (a : Signal.Mark) : Prop where
  ready : d*l ≤ span m g (thickness 4 j) a l
  slack : 2*(10*width l) ≤ span m g (thickness 4 j) a l
  left : 16*span m g (thickness 4 j) a l ≤ a.2.1 * width l
  right : a.2.1 * width l ≤ 8 * width m * g * span m g (thickness 4 j) a l
  gain : Single.gain α l (span m g (thickness 4 j) a l) ≤ exp (-c*j)
  offset : √(((10*width l:ℕ):ℝ)/span m g (thickness 4 j) a l) ≤ exp (-c*j)
  upper : B*((span m g (thickness 4 j) a l:ℝ)/l) ≤ exp (κ*j)

theorem rated (hb : 1 < width m) (hg : 8 ≤ g) (ha : 0 < α)
    (hB : 1 ≤ B) (d : ℕ) :
    ∃ c > (0:ℝ), ∃ κ ≥ (0:ℝ), ∀ᶠ j : ℕ in atTop, 4 ≤ thickness 4 j ∧
      ∀ {w : List Signal.Mark}, Parcel m g k j K w →
        ∀ i : Index w, ∀ L ≥ 1, Rated m g j L d α c B κ (w.get i) := by
  have hw := log_pos (by exact_mod_cast hb : (1:ℝ) < width m)
  let β := log (width m)/4
  have hβ : 0 < β := by unfold β; positivity
  refine ⟨min (β*α) (β/2),by positivity,1+log (width m),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,inverse_scale hb d,upper m (zero_le_one.trans hB)]
    with j hj hi hu
  have hh : 4 ≤ thickness 4 j :=
    (hj.trans (le_max_right ..)).trans (le_self_pow₀ (by omega) (by decide))
  refine ⟨hh,?_⟩
  intro w hp i L hL
  obtain ⟨h₁,h₂,h₃,h₄⟩ := span_size hb hg hh hp i L
  have h₅ : exp (β*j)*exp (β*j)*width L ≤ (span m g (thickness 4 j) (w.get i) L:ℝ) :=
    (mul_le_mul_of_nonneg_right hi.2.2 (Nat.cast_nonneg _)).trans (by exact_mod_cast h₃)
  have hs := ample L d hi.1 hi.2.1 h₅
  have hv := powers ha hi.2.1 h₅
  exact ⟨hs.1,hs.2,h₁,h₂,hv.1,hv.2,hu hL h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
