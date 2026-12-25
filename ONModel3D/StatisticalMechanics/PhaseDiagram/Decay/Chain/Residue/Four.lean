module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Row

/-! Two ordinary labels at a double label and four ordinary labels, for points whose shadows on
one axis are different, from the chain rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {m : ℕ} {e : Fin 3} {a b x y : Space}

/-- A common scale for points with different shadows on one axis. -/
theorem exists_scale (c : Fin m → Space) (h : ∀ k l, k ≠ l → c k e ≠ c l e) :
    ∃ r : ℝ, 0 < r ∧ (∀ k l, k ≠ l → Apart r (c k) (c l)) ∧
      ∀ k l, k ≠ l → 4 * r < |c k e - c l e| := by
  obtain ⟨r,hr,h1⟩ := exists_lower (fun z : Fin m × Fin m × Fin 3 => |c z.1 z.2.2 - c z.2.1 z.2.2|)
    (fun z => c z.1 z.2.2 ≠ c z.2.1 z.2.2) fun z hz => abs_pos.mpr (sub_ne_zero.mpr hz)
  refine ⟨r / 8,by positivity,fun k l hkl => ⟨fun h2 => h k l hkl (by rw [h2]),fun d => ?_⟩,
    fun k l hkl => ?_⟩
  · by_cases hd : c k d = c l d
    · exact .inl hd
    · right
      linarith [h1 (k,l,d) hd]
  · linarith [h1 (k,l,e) (h k l hkl)]

/-- `chain_rule` at points with different shadows on the axis `e`. -/
theorem shadow_rule (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν) (s : Bool)
    (u : Space) (c : Fin m → Space) (κ : Fin m → Kind) (hc : ∀ k l, k ≠ l → c k e ≠ c l e)
    (hu : ∀ k, u e ≠ c k e) : ∃ (L : ℕ) (ε : ℝ), 0 < ε ∧
      Tendsto (fun R => read i j ν (.spot s u :: word L ε c κ) R -
        ∑ k, ‖u - c k‖⁻¹ * (κ k).contract i j ν s (c k) (others L ε c κ k) R) atTop (𝓝 0) := by
  obtain ⟨r,hr,h1,h2⟩ := exists_scale (e := e) (Fin.cons u c : Fin (m + 1) → Space) fun k l => by
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) (fun l _ => ?_) l) (fun k => Fin.cases
      (fun _ => ?_) (fun l hl => ?_) l) k
    · exact hu l
    · exact (hu k).symm
    · exact hc k l fun h => hl (by rw [h])
  obtain ⟨L,hL⟩ := exists_nat_gt (‖(Fin.cons u c : Fin (m + 1) → Space)‖ + r)
  have h3 (k : Fin (m + 1)) : ‖(Fin.cons u c : Fin (m + 1) → Space) k‖ + r < L := by
    linarith [norm_le_pi_norm (Fin.cons u c : Fin (m + 1) → Space) k]
  refine ⟨L,r / 8,by positivity,chain_rule (r := r) h hij hf s (by positivity) (by linarith)
    (fun k l hkl => h1 k.succ l.succ fun h => hkl (Fin.succ_injective _ h))
    (fun k => h1 0 k.succ (Fin.succ_ne_zero k).symm) ⟨e,fun k => h2 0 k.succ (Fin.succ_ne_zero k).symm⟩
    (fun k => ⟨e,fun l hl => h2 k.succ l.succ fun h => hl (Fin.succ_injective _ h).symm⟩) (h3 0)
    fun k => h3 k.succ⟩

theorem spot_two (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hax : a e ≠ x e) (s : Bool) : Tendsto (fun R => read i j ν [.spot s a,.spot (!s) x] R - ‖a - x‖⁻¹)
      atTop (𝓝 0) := by
  obtain ⟨L,ε,hε,h1⟩ := shadow_rule h hij hf s a ![x] ![.single (!s)]
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (by simpa using hax)
  refine h1.congr fun R => ?_
  simp [word,others,Kind.pieces,Kind.contract,List.finRange_succ,read_nil]

/-- Two ordinary labels at a double label. -/
theorem leg_two (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hab : a e ≠ b e) (hax : a e ≠ x e) (hbx : b e ≠ x e) :
    Tendsto (fun R => read i j ν [.spot true a,.spot true b,.pole false x] R -
      2 * coefficient i j ν R * (‖a - x‖⁻¹ * ‖b - x‖⁻¹)) atTop (𝓝 0) := by
  obtain ⟨L,ε,hε,h1⟩ := shadow_rule h hij hf true a ![b,x] ![.single true,.double false]
    (by simpa [Fin.forall_fin_two] using ⟨hbx,hbx.symm⟩)
    (by simpa [Fin.forall_fin_two] using ⟨hab,hax⟩)
  obtain ⟨M,hM⟩ := (hf.positive h hij).norm_le
  have h2 := (tendsto_mul_zero hM (spot_two h hij hf hbx.symm false)).const_mul (2 * ‖a - x‖⁻¹)
  have h3 := h1.add h2
  simp only [mul_zero,add_zero] at h3
  refine h3.congr fun R => ?_
  have e1 : word L ε ![b,x] ![.single true,.double false] = [.spot true b,.pole false x] := rfl
  have e2 : others L ε ![b,x] ![.single true,.double false] 1 = [.spot true b] := rfl
  rw [e1,Fin.sum_univ_two,e2,norm_sub_rev b x]
  simp only [Matrix.cons_val,Kind.contract,Bool.not_true,Bool.not_false,Bool.true_eq_false,ite_false,ite_true]
  ring

/-- Four ordinary labels. -/
theorem spot_four (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hf : IsFree i j ν)
    (hab : a e ≠ b e) (hax : a e ≠ x e) (hay : a e ≠ y e) (hbx : b e ≠ x e) (hby : b e ≠ y e)
    (hxy : x e ≠ y e) :
    Tendsto (fun R => read i j ν [.spot true a,.spot true b,.spot false x,.spot false y] R -
      (‖a - x‖⁻¹ * ‖b - y‖⁻¹ + ‖a - y‖⁻¹ * ‖b - x‖⁻¹)) atTop (𝓝 0) := by
  obtain ⟨L,ε,hε,h1⟩ := shadow_rule h hij hf true a ![b,x,y] ![.single true,.single false,.single false]
    (by
      intro k l hkl
      fin_cases k <;> fin_cases l <;> try exact absurd rfl hkl
      exacts [hbx,hby,hbx.symm,hxy,hby.symm,hxy.symm])
    (by
      intro k
      fin_cases k
      exacts [hab,hax,hay])
  have h2 := (spot_two h hij hf hby true).const_mul ‖a - x‖⁻¹
  have h3 := (spot_two h hij hf hbx true).const_mul ‖a - y‖⁻¹
  have h4 := (h1.add h2).add h3
  simp only [mul_zero,add_zero] at h4
  refine h4.congr fun R => ?_
  have e1 : word L ε ![b,x,y] ![.single true,.single false,.single false] =
      [.spot true b,.spot false x,.spot false y] := rfl
  have e2 : others L ε ![b,x,y] ![.single true,.single false,.single false] 1 =
      [.spot true b,.spot false y] := rfl
  have e3 : others L ε ![b,x,y] ![.single true,.single false,.single false] 2 =
      [.spot true b,.spot false x] := rfl
  rw [e1,Fin.sum_univ_three,e2,e3]
  simp only [Matrix.cons_val,Kind.contract,Bool.not_true,Bool.not_false,Bool.true_eq_false,
    ite_false,ite_true]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
