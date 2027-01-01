module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Collar.Pair

/-! The same modular group of the represented unit disk sends the inner filter into the smaller disk and the outer filter into the commutant of the larger disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Real (exp log)

variable {b t K : ℝ}

open Rigid.Special.Axis.Dilation (Space Speed core unit core_mono core_translate)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk disk_standard
  disk_dilate cones heats)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate conjugate_mul conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular (unitary standard automorphism)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    (S : Space G T V) (h : Speed G T)

local notation "d₁" => disk_standard h one_pos
local notation "u₁" => unitary (standard (d₁).1 (d₁).2)

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (mem_conjugate)
open Thermal.Dose.Transport.Physical (disc)

variable {M : Set ℂ → VonNeumannAlgebra H}
    (hd : ∀ r, M (disc r) = disk G r)
    (u : Cyclic (M (disc 1)) G.vacuum) (v : Cyclic (M (disc 1)).commutant G.vacuum)

include S h hd in
theorem collar (hK : 0 ≤ K) (ht : |t| ≤ K+2) :
    conjugate (unitary (standard u v) t) (M (disc (1/2))) ≤ M (disc (1-Collar.gap K)) ∧
    conjugate (unitary (standard u v) t) (M (disc 2)).commutant ≤
      (M (disc (1+Collar.gap K))).commutant := by
  have he {A B : VonNeumannAlgebra H} (h : A = B) (f : Cyclic A G.vacuum)
      (g : Cyclic A.commutant G.vacuum) (f' : Cyclic B G.vacuum)
      (g' : Cyclic B.commutant G.vacuum) : standard f g = standard f' g' := by
    subst B
    rfl
  rw [he (hd 1) u v (d₁).1 (d₁).2,hd,hd,hd,hd]
  exact ⟨Collar.inner S h ht,Collar.outer S h hK ht⟩

include S h hd in
theorem collar_test (hK : 0 ≤ K) (ht : |t| ≤ K+2)
    {X Y : H →L[ℂ] H} (hX : X ∈ M (disc (1/2))) (hY : Y ∈ (M (disc 2)).commutant) :
    (unitary (standard u v) t).conjStarAlgEquiv X ∈ M (disc (1-Collar.gap K)) ∧
    (unitary (standard u v) t).conjStarAlgEquiv Y ∈ (M (disc (1+Collar.gap K))).commutant := by
  obtain ⟨hi,ho⟩ := collar S h hd u v hK ht
  refine ⟨hi ?_,ho ?_⟩
  · rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact hX
  rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
  exact hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
