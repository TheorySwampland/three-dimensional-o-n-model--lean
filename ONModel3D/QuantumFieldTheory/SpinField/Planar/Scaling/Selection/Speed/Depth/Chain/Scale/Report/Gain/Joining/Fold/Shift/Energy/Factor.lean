module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Energy.Move

/-! The two tilted weights have exactly the same local factor once the long terms are set aside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy

open Finset PowerSeries WordJet
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open Chain.Scale.Report.Gain.Carrier (energy energy_word energy_support Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move
variable {A : Type} {i j k r n N M : ℕ} {u v : Site} {d D c B δ : ℝ}
    {H : ℕ → Layers A} {I : Finset ℕ} {V : Finset Site}

def near (H : ℕ → Layers A) (N : ℕ) (x : Word A (4*N)) := Shield.tilt (core H N x)

def rest (H : ℕ → Layers A) {N M : ℕ} {v : Site}
    (h : τ v (box (4*N)) ⊆ box M) (x : Word A M) :=
  Shield.tilt (short H N M x-core H N (crop h x))

theorem near_one (H : ℕ → Layers A) (N : ℕ) (x : Word A (4*N)) :
    constantCoeff (near H N x) = 1 := Shield.tilt_unit (zero ..)

theorem rest_one (H : ℕ → Layers A) (h : τ v (box (4*N)) ⊆ box M) (x : Word A M) :
    constantCoeff (rest H h x) = 1 := by
  apply Shield.tilt_unit
  simp only [short,core,map_sub,zero,sub_zero]

theorem rest_same (H : ℕ → Layers A) (h : τ v (box (4*N)) ⊆ box M)
    (hv : τ v (box N) ⊆ sites M) (x y : Word A M)
    (he : band N v x = band N v y) : rest H h x = rest H h y :=
  congrArg Shield.tilt (crop_difference h hv H x y (band_read he))

theorem factor (H : ℕ → Layers A) (h : τ v (box (4*N)) ⊆ box M) (x : Word A M) :
    near H N (crop h x) * rest H h x = Shield.tilt (short H N M x) := by
  have he : constantCoeff (short H N M x-core H N (crop h x)) = 0 := by
    simp only [short,core,map_sub,zero,sub_zero]
  rw [near,rest,← Shield.tilt_add (show constantCoeff (core H N (crop h x)) = 0 from zero ..)
    he,add_comm,sub_add_cancel]

def remainder (H : ℕ → Layers A) (N : ℕ) (x : Word A (4*N)) :=
  Shield.tilt (short H N (4*N) x-core H N x)

theorem remainder_one (H : ℕ → Layers A) (N : ℕ) (x : Word A (4*N)) :
    constantCoeff (remainder H N x) = 1 := by
  apply Shield.tilt_unit
  simp only [short,core,map_sub,zero,sub_zero]

theorem exact_small (H : ℕ → Layers A) (N : ℕ) :
    Marginal.weight H (4*N) = fun x => near H N x * remainder H N x := by
  funext x
  have he : constantCoeff (short H N (4*N) x-core H N x) = 0 := by
    simp only [short,core,map_sub,zero,sub_zero]
  rw [near,remainder,← Shield.tilt_add (show constantCoeff (core H N x) = 0 from zero ..)
    he,add_comm,sub_add_cancel,Marginal.weight,entire]
  rfl

theorem remainder_same (H : ℕ → Layers A) (x y : Word A (4*N))
    (he : Lattice.curtain N x = Lattice.curtain N y) :
    remainder H N x = remainder H N y := by
  have hz (S : Finset Site) : τ (0:Site) S = S := by
    ext i
    simpa only [zero_add] using (mem_move (Λ := S) 0 i)
  have hc : τ 0 (box (4*N)) ⊆ box (4*N) := (hz _).le
  have hv : τ 0 (box N) ⊆ sites (4*N) := by
    rw [hz,sites]
    exact box_subset (by omega)
  have hh (z : Word A (4*N)) : crop hc z = z := by
    funext i
    exact congrArg z (Subtype.ext (zero_add _))
  apply congrArg Shield.tilt
  have hd := crop_difference hc hv H x y (fun i hi =>
    congrFun he ⟨i,by rwa [hz] at hi⟩)
  rwa [hh,hh] at hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Energy
end
