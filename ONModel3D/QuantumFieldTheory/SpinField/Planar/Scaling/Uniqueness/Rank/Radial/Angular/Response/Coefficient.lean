module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Integration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Radial

/-! The three measured coefficients are obtained on the same outer
windows and with the same incoming angular table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response

open Filter MeasureTheory QFTInfra.Foundation Critical.Interaction
open Stress.Insertion.Radial (Good)
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ : ℝ} {m : ℕ}
    {ι : Type*} {l : Filter ι} {A : Data ι} {x : Magnetic K Δ}
    {q : Fin m → Bool} {v : Config 2 m → ℝ}

theorem Source.constant_report [l.NeBot] (h : Source l A x) (g : Geometry K Δ)
    (hv : WindowWeight v) (hg : ∀ z ∈ tsupport v, Good z) :
    Report l volume
      (fun i z => v z * A.pair i (cut ((A.probe i).mode q z)))
      (fun z => v z * ⟪Double.wedge (vacuum K Δ) x,
        Double.wedge (vacuum K Δ) (point K Δ q z)⟫_ℝ) := by
  let b : Fin 0 → Bool := Fin.elim0
  have h₀ : WindowWeight (fun _ : Config 2 0 => (1:ℝ)) :=
    ⟨continuous_const,isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _),
      fun _ _ j => Fin.elim0 j⟩
  have hf := h.panel b b q h₀ hv
  rw [Measure.volume_eq_prod] at hf
  have he : (volume : Measure (Config 2 0)).real Set.univ = 1 := by
    rw [measureReal_def,volume_pi,Measure.pi_empty_univ,ENNReal.toReal_one]
  apply hf.collapse.congr
  · intro i z
    rw [integral_unique,he,one_smul,one_mul,mode_empty]
    have h : Lattice.tensor (1 : Lattice.Angle) 1 = 1 := by
      ext u
      simp [Lattice.tensor_apply]
    rw [h,one_mul]
  · intro z
    rw [integral_unique,he,one_smul,one_mul]
    by_cases hz : z ∈ tsupport v
    · rw [alternate_empty g _ _ _ (hg z hz)]
    simp [image_eq_zero_of_notMem_tsupport hz]

variable (Z : Lattice.Zone) {κ : Location → ℝ} (hκ : Continuous κ) (hκs : tsupport κ ⊆ Z.site)

include hκ hκs in
theorem Source.first_report [l.NeBot] (h : Source l A x) (hv : WindowWeight v) :
    Report l volume
      (fun i z => ∫ u in Z.site, (κ u * v z) * A.pair i
        (Lattice.tensor ((A.probe i).mode ![true,false] (two u))
          ((A.probe i).mode ![true,false] (two u)) * cut ((A.probe i).mode q z)))
      (fun z => ∫ u in Z.site, (κ u * v z) *
        ⟪Double.wedge (vacuum K Δ) x,alternate K Δ ![true,false] ![true,false] q (two u) z⟫_ℝ) := by
  let b := ![true,false]
  let k (u : Config 2 2) : Location := (u 0,u 1)
  have hk : Continuous k := (continuous_apply 0).prodMk (continuous_apply 1)
  have he (u : Config 2 2) : two (k u) = u := by
    funext j
    fin_cases j <;> rfl
  have hw : WindowWeight (κ ∘ k) :=
    WindowWeight.transport Z.site Z.site_compact two k continuous_two hk he
      (fun p hp j => ⟨(Z.valid p hp).2.1 j,(Z.valid p hp).2.2 j⟩) hκ hκs
  have hf := h.panel b b q hw hv
  rw [Measure.volume_eq_prod] at hf
  have h' := hf.reindex (two_preserving.prod (MeasurePreserving.id _))
    (two_embedding.prodMap MeasurableEmbedding.id)
  have hz (u : Location) (hu : u ∉ Z.site) : κ u = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hu (hκs h))
  have h' := h'.restrict_first Z.site_compact.measurableSet
    (fun i p hp => by change (κ p.1 * v p.2) * _ = 0; rw [hz p.1 hp,zero_mul,zero_mul])
    (fun p hp => by change (κ p.1 * v p.2) * _ = 0; rw [hz p.1 hp,zero_mul,zero_mul])
  exact h'.collapse

include hκ hκs in
theorem Source.second_report [l.NeBot] (h : Source l A x) (hv : WindowWeight v) (b : Bool) :
    Report l volume
      (fun i z => ∫ u in Z.clear, ((κ u.1 * κ u.2) * v z) * A.pair i
        (Lattice.tensor ((A.probe i).mode (signs4 b) (four u))
          ((A.probe i).mode (signs4 (!b)) (four u)) * cut ((A.probe i).mode q z)))
      (fun z => ∫ u in Z.clear, ((κ u.1 * κ u.2) * v z) *
        ⟪Double.wedge (vacuum K Δ) x,alternate K Δ (signs4 b) (signs4 (!b)) q (four u) z⟫_ℝ) := by
  let w (u : Location × Location) := κ u.1 * κ u.2
  let k (u : Config 2 4) : Location × Location := ((u 0,u 1),(u 2,u 3))
  have hk : Continuous k := ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk
    ((continuous_apply 2).prodMk (continuous_apply 3))
  have he (u : Config 2 4) : four (k u) = u := by
    funext j
    fin_cases j <;> rfl
  have hs : tsupport w ⊆ Z.square := by
    apply closure_minimal ?_ Z.square_compact.isClosed
    intro u hu
    exact ⟨hκs (subset_tsupport _ (left_ne_zero_of_mul hu)),
      hκs (subset_tsupport _ (right_ne_zero_of_mul hu))⟩
  have hw : WindowWeight (w ∘ k) :=
    WindowWeight.transport Z.square Z.square_compact four k continuous_four hk he
      (fun u hu j => by
        have h₁ := Z.valid u.1 hu.1
        have h₂ := Z.valid u.2 hu.2
        fin_cases j
        · exact ⟨h₁.2.1 0,h₁.2.2 0⟩
        · exact ⟨h₁.2.1 1,h₁.2.2 1⟩
        · exact ⟨h₂.2.1 0,h₂.2.2 0⟩
        · exact ⟨h₂.2.1 1,h₂.2.2 1⟩)
      ((hκ.comp continuous_fst).mul (hκ.comp continuous_snd)) hs
  have hf := h.panel (signs4 b) (signs4 (!b)) q hw hv
  rw [Measure.volume_eq_prod] at hf
  have h' := hf.reindex (four_preserving.prod (MeasurePreserving.id _))
    (four_embedding.prodMap MeasurableEmbedding.id)
  have hz (u : Location × Location) (hu : u ∉ Z.square) : w u = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hu (hs h))
  have h' := h'.restrict_first Z.square_compact.measurableSet
    (fun i p hp => by change (w p.1 * v p.2) * _ = 0; rw [hz p.1 hp,zero_mul,zero_mul])
    (fun p hp => by change (w p.1 * v p.2) * _ = 0; rw [hz p.1 hp,zero_mul,zero_mul])
  rw [← Measure.restrict_congr_set Z.clear_ae] at h'
  exact h'.collapse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response
end
