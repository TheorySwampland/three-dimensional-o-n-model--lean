module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Recursion

/-! Far sites after a prefix which carries one more clock around its first site. For a fixed small window the marked time on the far sites still vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ φ ψ Ψ : Space → ℝ}
  {α s ρ₀ ρ δ C₀ η : ℝ} {l A B : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞}

theorem below_list {K : Type*} (R : List K) {f : K → ι → ℝ≥0∞}
    (h : ∀ p ∈ R, Below 𝒰 (f p) fun _ => 0) : Below 𝒰 (fun i => (R.map fun p => f p i).sum) fun _ => 0 := by
  induction R with
  | nil => exact .of_le (.of_forall fun _ => by simp)
  | cons p R ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h p List.mem_cons_self).zero_add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The marked stage on the far sites before the weight σ. -/
def Medium.lateral (M : Medium) (G : Space → ℝ) (α ρ η : ℝ) (κ φ : Space → ℝ) (σ : M.I → ℝ≥0∞) :
    M.I → Reading M.I :=
  fun u r => ∑ y, (M.far G α ρ η κ κ r).indicator (fun y => M.mark φ y * beat M.graph σ u y r) y

theorem Medium.measurable_lateral (M : Medium) (κ φ : Space → ℝ) (σ : M.I → ℝ≥0∞) (u : M.I) :
    Measurable (M.lateral G α ρ η κ φ σ u) :=
  measurable_part M.graph (M.seen_far κ κ) _ _ u

/-- One place of the additional clock. -/
theorem Start.far_place (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ)
    (hA : Windows A ρ) (hB : Windows B ρ) (hφ : Window φ ρ) (hh : Window h ρ₀) (hκ : Window κ ρ)
    (hη : 0 < η) (hs : ρ₀ + δ ≤ s) (hs' : s < ρ) (hΨ : Focus G C₀ Ψ δ) :
    Below 𝒰 (fun i => ∑ b, (M i).raw h b * mass (M i).graph (Pi.single b 1)
      (A.map (M i).mark ++ (M i).tag Ψ b :: B.map (M i).mark)
        ((M i).lateral G α ρ η κ φ (σ i)) (M i).q) fun _ => 0 := by
  have hhρ := Window.mono hh (by linarith only [hΨ.scale_nonneg,hs,hs'] : ρ₀ ≤ ρ)
  obtain ⟨d,hd,ho⟩ := Window.uniform hΨ.window one_pos
  obtain ⟨T,χ,h₁,h₂,h₃⟩ := exists_cells hs' hd
  let K (i : ι) (y b : (M i).I) := mass (M i).graph (Pi.single b 1)
    (A.map (M i).mark ++ Pi.single y 1 :: B.map (M i).mark) ((M i).lateral G α ρ η κ φ (σ i)) (M i).q
  have hmL (i : ι) (u : (M i).I) := (M i).measurable_lateral (G := G) (α := α) (ρ := ρ) (η := η)
    κ φ (σ i) u
  have hmove (i : ι) : (∑ b, (M i).raw h b * mass (M i).graph (Pi.single b 1)
      (A.map (M i).mark ++ (M i).tag Ψ b :: B.map (M i).mark)
        ((M i).lateral G α ρ η κ φ (σ i)) (M i).q) = (M i).moving Ψ h (K i) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mass_middle _ (hmL i),Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => (mul_assoc ..).symm
  have hfix (i : ι) (w f : Space → ℝ) : (M i).fixed w f (K i) =
      part (M i).graph ((M i).raw f) ((A ++ w :: B).map (M i).mark) ((M i).mark φ) (σ i)
        ((M i).far G α ρ η κ κ) (M i).q := by
    refine Eq.trans ?_ (mass_start (M i).graph (l := (A ++ w :: B).map (M i).mark)
      (Φ := (M i).lateral G α ρ η κ φ (σ i)) (q := (M i).q) ((M i).raw f)).symm
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [List.map_append,List.map_cons,mass_middle _ (hmL i),Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_assoc ..
  have hw {w : Space → ℝ} (hw : Window w ρ) : Windows (A ++ w :: B) ρ :=
    hA.append (Windows.append (l := [w]) (.single hw) hB)
  simp only [hmove]
  refine Below.trans (.of_le (.of_forall fun i => ((M i).moving_cells hh hΨ.window hs hs' h₁ h₂ h₃
    zero_le_one ho (K i)).1)) ?_
  simp only [hfix]
  refine Below.zero_add ?_ (Below.zero_mul ENNReal.ofReal_ne_top
    (hσ.far_behind hM (hw (cut_window hs')) hφ hhρ hκ hκ hη))
  have h := Below.sum (𝒰 := 𝒰) T (b := fun _ _ => 0) fun p hp =>
    hσ.far_behind hM (hw (h₁ p hp)) hφ (Window.mul hhρ (hΨ.window.continuous.comp
      (continuous_const.sub continuous_id)) fun _ => hΨ.window.nonneg _ : Window (fun b => h b * Ψ (p-b)) ρ)
      hκ hκ hη
  simpa only [Finset.sum_const_zero] using h

/-- The far sites with the clock around the first site as an additional weight. -/
theorem Start.far_tagged (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ)
    (hl : Windows l ρ) (hne : l ≠ []) (hφ : Window φ ρ) (hh : Window h ρ₀) (hκ : Window κ ρ)
    (hη : 0 < η) (hs : ρ₀ + δ ≤ s) (hs' : s < ρ) (hΨ : Focus G C₀ Ψ δ) :
    Below 𝒰 (fun i => ∑ b, (M i).raw h b * mass (M i).graph (Pi.single b 1) (l.map (M i).mark)
      (fun u r => (M i).watch Ψ b r * (M i).lateral G α ρ η κ φ (σ i) u r) (M i).q) fun _ => 0 := by
  obtain ⟨l,ψ,rfl⟩ := List.eq_nil_or_concat l |>.resolve_left hne
  rw [List.concat_eq_append] at hl ⊢
  have hl' : Windows l ρ := fun φ hφ => hl φ (List.mem_append_left _ hφ)
  have hψ : Windows [ψ] ρ := fun φ hφ => hl φ (List.mem_append_right _ hφ)
  have he (i : ι) : (∑ b, (M i).raw h b * mass (M i).graph (Pi.single b 1)
      ((l ++ [ψ]).map (M i).mark) (fun u r => (M i).watch Ψ b r *
        (M i).lateral G α ρ η κ φ (σ i) u r) (M i).q) =
      ((inner l).map fun p => ∑ b, (M i).raw h b * mass (M i).graph (Pi.single b 1)
        (p.1.map (M i).mark ++ (M i).tag Ψ b :: (p.2 ++ [ψ]).map (M i).mark)
          ((M i).lateral G α ρ η κ φ (σ i)) (M i).q).sum +
      ∑ b, (M i).raw h b * mass (M i).graph (Pi.single b 1)
        (l.map (M i).mark ++ (M i).tag Ψ b :: [ψ].map (M i).mark)
          ((M i).lateral G α ρ η κ φ (σ i)) (M i).q := by
    have hone (b : (M i).I) : mass (M i).graph (Pi.single b 1) ((l ++ [ψ]).map (M i).mark)
        (fun u r => (M i).watch Ψ b r * (M i).lateral G α ρ η κ φ (σ i) u r) (M i).q =
        ((inner l).map fun p => mass (M i).graph (Pi.single b 1)
          (p.1.map (M i).mark ++ (M i).tag Ψ b :: (p.2 ++ [ψ]).map (M i).mark)
            ((M i).lateral G α ρ η κ φ (σ i)) (M i).q).sum +
        mass (M i).graph (Pi.single b 1) (l.map (M i).mark ++ (M i).tag Ψ b :: [ψ].map (M i).mark)
          ((M i).lateral G α ρ η κ φ (σ i)) (M i).q := by
      have hm := mass_lag (M i).graph (σ := Pi.single b 1) (l := l.map (M i).mark) (M i).nonneg
        ((M i).mark ψ) ((M i).tag Ψ b)
        ((M i).measurable_lateral (G := G) (α := α) (ρ := ρ) (η := η) κ φ (σ i))
      rw [List.map_append,List.map_cons,List.map_nil]
      refine hm.trans ((sum_insert _ _ _).trans ?_)
      rw [inner_map,List.map_map]
      simp only [Function.comp_def,List.append_assoc,List.cons_append,List.nil_append,
        List.map_append,List.map_cons,List.map_nil]
    simp only [hone,mul_add,Finset.sum_add_distrib]
    congr 1
    have hs : ∀ R : List (List (Space → ℝ) × List (Space → ℝ)),
        ∀ F : List (Space → ℝ) × List (Space → ℝ) → (M i).I → ℝ≥0∞,
        ∑ b, (M i).raw h b * (R.map fun p => F p b).sum =
          (R.map fun p => ∑ b, (M i).raw h b * F p b).sum := by
      intro R F
      induction R with
      | nil => simp
      | cons p R ih => simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]
    exact hs _ fun p b => mass (M i).graph (Pi.single b 1)
      (p.1.map (M i).mark ++ (M i).tag Ψ b :: (p.2 ++ [ψ]).map (M i).mark)
        ((M i).lateral G α ρ η κ φ (σ i)) (M i).q
  simp only [he]
  refine Below.zero_add (below_list _ fun p hp => ?_)
    (hσ.far_place hM hl' hψ hφ hh hκ hη hs hs' hΨ)
  have hp' := (inner_spec l p hp).1
  exact hσ.far_place hM (fun φ hφ => hl' φ (hp' ▸ List.mem_append_left _ hφ))
    (Windows.append (fun φ hφ => hl' φ (hp' ▸ List.mem_append_right _ hφ)) hψ) hφ hh hκ hη hs hs' hΨ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
