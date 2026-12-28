module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Window

/-! The observable paired with the exterior magnetic windows may be any
bounded local reading. A change in one window remains a product with
an explicitly subtracted weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open QFTInfra.Lattice.MaximalCorrelation (translate)

namespace ContactGrid

variable {n : ℕ} {X : Observable}

/-- One local observable at x with finite magnetic windows. -/
def packetMoment (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (x : Site) (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) : ℝ :=
  ∫ σ, X (translate x σ) * packet z b l Y g σ ∂ν.toMeasure

theorem packet_sub (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Y : Fin n → Finset Site) (g h : Fin n → Site → ℝ)
    (i : Fin n) (he : ∀ j, j ≠ i → h j = g j) :
    packet z b l Y g - packet z b l Y h =
      packet z b l Y (Function.update g i (g i - h i)) := by
  funext σ
  have hprod (d : Fin n → Site → ℝ) :
      packet z b l Y d σ = window z b (l i) (Y i) (d i) σ *
        ∏ j ∈ Finset.univ.erase i, window z b (l j) (Y j) (d j) σ :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hs (d : Fin n → Site → ℝ) (hd : ∀ j, j ≠ i → d j = g j) :
      ∏ j ∈ Finset.univ.erase i, window z b (l j) (Y j) (d j) σ =
        ∏ j ∈ Finset.univ.erase i, window z b (l j) (Y j) (g j) σ :=
    Finset.prod_congr rfl fun j hj => by rw [hd j (Finset.mem_erase.mp hj).1]
  rw [Pi.sub_apply, hprod, hprod, hprod, hs h he,
    hs (Function.update g i (g i - h i)) (fun _ hj => Function.update_of_ne hj _ _),
    Function.update_self, window_sub, Pi.sub_apply, sub_mul]

theorem packetMoment_sub (ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : IsBoundedObservable X)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) (x : Site)
    (Y : Fin n → Finset Site) (g h : Fin n → Site → ℝ)
    (i : Fin n) (he : ∀ j, j ≠ i → h j = g j) :
    packetMoment ν X z b l x Y g - packetMoment ν X z b l x Y h =
      packetMoment ν X z b l x Y (Function.update g i (g i - h i)) := by
  have hi (w : Fin n → Site → ℝ) :=
    ((hX.translate x).mul (packet_bounded z b l Y w)).integrable ν
  unfold packetMoment
  rw [← integral_sub (hi g) (hi h), ← packet_sub z b l Y g h i he]
  simp only [Pi.sub_apply, mul_sub]

theorem packetMoment_filter (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) (x : Site)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) :
    packetMoment ν X z b l x Y g =
      packetMoment ν X z b l x (fun i => (Y i).filter (fun v => g i v ≠ 0)) g := by
  unfold packetMoment
  rw [← packet_filter z b l Y g (fun i v => g i v ≠ 0) (fun _ _ _ h => h)]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
