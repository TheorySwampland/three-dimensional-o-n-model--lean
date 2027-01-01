module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Merge

/-! A signed permutation preserves packet separation, isolation and cardinality. No choice of output anchor is involved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Finset
open Register (Packet Isolated Alone)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {D E : Finset (Finset Site)} {H δ q : ℝ} {a : ℕ}

def rotate (g : Group3) (X : Finset Site) := X.image (site g.1)
def packet (g : Group3) (D : Finset (Finset Site)) := D.image (rotate g)

theorem rotate_injective (g : Group3) : Function.Injective (rotate g) :=
  Function.LeftInverse.injective (show Function.LeftInverse (rotate g⁻¹) (rotate g) from
    Seed.reverse_image g)

theorem rotate_card (g : Group3) (X : Finset Site) : (rotate g X).card = X.card :=
  card_image_of_injective _ (site g.1).injective

theorem packet_card (g : Group3) (D : Finset (Finset Site)) : (packet g D).card = D.card :=
  card_image_of_injective _ (rotate_injective g)

theorem packet_size (g : Group3) (D : Finset (Finset Site)) :
    Register.size (packet g D) = Register.size D := by
  rw [Register.size,packet,sum_image (rotate_injective g).injOn]
  exact sum_congr rfl fun i _ => rotate_card _ _

theorem rotate_length (g : Group3) (i j : Site) : ‖site g.1 i - site g.1 j‖ = ‖i-j‖ :=
  le_antisymm (Seed.length g i j) (by simpa using Seed.length g⁻¹ (site g.1 i) (site g.1 j))


theorem rotated (g : Group3) (h : Packet H D) : Packet H (packet g D) := by
  constructor
  · intro U hu
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
    exact Seed.connected g (h.connected X hX)
  intro U hu V hv hn i hi j hj
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hu
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  rw [rotate_length g]
  exact h.apart A hA B hB (fun he => hn (congrArg _ he)) x hx y hy

theorem isolated : Isolated m H (packet g D) (rotate g X) ↔ Isolated m H D X := by
  rw [Isolated,rotate_card,Isolated]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h Y hy hn x hx y hy'
    have he := h (rotate g Y) (mem_image_of_mem _ hy) ((rotate_injective g).ne hn)
      _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy')
    rwa [rotate_length g] at he
  intro h V hv hn i hi j hj
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  rw [rotate_length g]
  exact h B hB (fun he => hn (congrArg _ he)) x hx y hy


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
